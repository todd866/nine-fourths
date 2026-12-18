import Unification.Folds
import Unification.PrimeOrbitStates

namespace Unification.PrimeDuality

open TimeInfiniteD MeasureTheory Filter Set
open scoped BigOperators Topology

noncomputable section

local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-! ## Characters indexed by exponent vectors -/

/-- The observable of the whole indexed by an integer exponent vector `k`: the phase
`Σ k_p x_p` placed on the unit circle. -/
def primeChar (k : Nat.Primes →₀ ℤ) (x : PrimeTorus) : Circle :=
  AddCircle.toCircle (combinationPhase k x)

theorem combinationPhase_flow' (k : Nat.Primes →₀ ℤ) (t : ℝ) :
    combinationPhase k (primeFlow t) = ((t * frequency k : ℝ) : Phase) := by
  let q := QuotientAddGroup.mk' (AddSubgroup.zmultiples (2 * Real.pi))
  change _ = q (t * frequency k)
  simp only [frequency_eq_sum, Finsupp.sum, Finset.mul_sum, map_sum]
  apply Finset.sum_congr rfl
  intro p _
  change k p • ((t * Real.log (p.val : ℝ) : ℝ) : Phase) = ((t * _ : ℝ) : Phase)
  rw [← AddCircle.coe_zsmul, zsmul_eq_mul]
  congr 1
  ring

theorem toCircle_coe (θ : ℝ) : ((AddCircle.toCircle (θ : Phase) : Circle) : ℂ) =
    Complex.exp (θ * Complex.I) := by
  rw [AddCircle.toCircle_apply_mk, Circle.coe_exp, div_self Real.two_pi_pos.ne', one_mul]

/-- Along the flow, the character `k` reads `exp(i t Σ k_p log p)`. -/
theorem primeChar_flow (k : Nat.Primes →₀ ℤ) (t : ℝ) :
    (primeChar k (primeFlow t) : ℂ) = Complex.exp (Complex.I * (t * frequency k)) := by
  rw [primeChar, combinationPhase_flow', toCircle_coe, mul_comm, Complex.ofReal_mul]


theorem combinationPhase_add_left (k l : Nat.Primes →₀ ℤ) (x : PrimeTorus) :
    combinationPhase (k + l) x = combinationPhase k x + combinationPhase l x :=
  Finsupp.sum_add_index' (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)

theorem combinationPhase_add_right (k : Nat.Primes →₀ ℤ) (x y : PrimeTorus) :
    combinationPhase k (x + y) = combinationPhase k x + combinationPhase k y := by
  simp only [combinationPhase, Finsupp.sum, Pi.add_apply, smul_add, Finset.sum_add_distrib]

/-- **THEOREM** (multiplicative in the index). -/
theorem primeChar_add (k l : Nat.Primes →₀ ℤ) :
    primeChar (k + l) = primeChar k * primeChar l := by
  funext x
  simp [primeChar, combinationPhase_add_left, AddCircle.toCircle_add]

theorem primeChar_zero : primeChar 0 = 1 := by
  funext x
  simp [primeChar, combinationPhase]

/-- **THEOREM** (each `primeChar k` is a character of the whole). -/
theorem primeChar_translate (k : Nat.Primes →₀ ℤ) (x y : PrimeTorus) :
    primeChar k (x + y) = primeChar k x * primeChar k y := by
  simp [primeChar, combinationPhase_add_right, AddCircle.toCircle_add]

theorem continuous_combinationPhase (k : Nat.Primes →₀ ℤ) : Continuous (combinationPhase k) :=
  continuous_finsetSum _ fun p _ => continuous_zsmul (k p) |>.comp (continuous_apply p)

theorem continuous_primeChar (k : Nat.Primes →₀ ℤ) : Continuous (primeChar k) :=
  AddCircle.continuous_toCircle.comp (continuous_combinationPhase k)

/-! ## The rationals as exponent vectors -/

/-- The exponent vector of a natural number: `p ↦ v_p(n)`, as integers. -/
def natExponent (n : ℕ) : Nat.Primes →₀ ℤ :=
  (Finsupp.comapDomain (fun p : Nat.Primes => (p : ℕ)) n.factorization
    (fun _ _ _ _ h => Subtype.ext h)).mapRange ((↑) : ℕ → ℤ) Nat.cast_zero

/-- The exponent vector of a rational: `p ↦ v_p(num) - v_p(den)`. For `q ≠ 0` this is the
`p`-adic valuation of `q`. -/
def ratExponent (q : ℚ) : Nat.Primes →₀ ℤ := natExponent q.num.natAbs - natExponent q.den

theorem frequency_sub (k l : Nat.Primes →₀ ℤ) : frequency (k - l) = frequency k - frequency l := by
  simp only [frequency, CombinationTones.integerCombinationTone_eq_linearCombination, map_sub]

theorem frequency_add (k l : Nat.Primes →₀ ℤ) : frequency (k + l) = frequency k + frequency l := by
  simp only [frequency, CombinationTones.integerCombinationTone_eq_linearCombination, map_add]

theorem frequency_neg (k : Nat.Primes →₀ ℤ) : frequency (-k) = -frequency k := by
  simp only [frequency, CombinationTones.integerCombinationTone_eq_linearCombination, map_neg]

/-- The tone of a natural number's exponent vector is `log n`. -/
theorem frequency_natExponent (n : ℕ) : frequency (natExponent n) = Real.log n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [natExponent, frequency_eq_sum]
  have h := CombinationTones.sum_mul_log_eq_log_prod (Primes.primeFactorization ⟨n, hn⟩)
  have h2 := Unification.Primes.ofPrimeFinsupp_primeFactorization ⟨n, hn⟩
  rw [h2, PNat.mk_coe] at h
  have hg := CombinationTones.gasEnergy_eq_integerCombination (Primes.primeFactorization ⟨n, hn⟩)
  rw [← h]
  refine hg.symm.trans ?_
  simp [Primes.gasEnergy, Primes.modeEnergy]

/-- The tone of a rational's exponent vector is `log |q|`. -/
theorem frequency_ratExponent (q : ℚ) : frequency (ratExponent q) = Real.log |(q : ℝ)| := by
  rw [ratExponent, frequency_sub, frequency_natExponent, frequency_natExponent]
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  have hnum : (q.num.natAbs : ℝ) ≠ 0 := by exact_mod_cast Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hq)
  have hden : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  rw [← Real.log_div hnum hden]
  congr 1
  rw [Rat.cast_def]
  rw [abs_div, Nat.cast_natAbs, Int.cast_abs, abs_of_pos (by exact_mod_cast q.den_pos : (0 : ℝ) < q.den)]

/-- Unique factorisation in the form used here: an exponent vector is fixed by its tone. -/
theorem frequency_injective : Function.Injective frequency :=
  CombinationTones.integerCombinationTone_injective

theorem ratExponent_mul {q r : ℚ} (hq : q ≠ 0) (hr : r ≠ 0) :
    ratExponent (q * r) = ratExponent q + ratExponent r := by
  apply frequency_injective
  rw [frequency_add, frequency_ratExponent, frequency_ratExponent, frequency_ratExponent,
    Rat.cast_mul, abs_mul, Real.log_mul (by simpa using hq) (by simpa using hr)]

theorem ratExponent_one : ratExponent 1 = 0 := frequency_injective (by
  rw [frequency_ratExponent]; simp [frequency_eq_sum])

/-- The positive rational `∏ p ^ k_p` reconstructed from an exponent vector. -/
def ofExponent (k : Nat.Primes →₀ ℤ) : ℚ := k.prod fun p z => ((p : ℕ) : ℚ) ^ z

theorem ofExponent_pos (k : Nat.Primes →₀ ℤ) : 0 < ofExponent k :=
  Finset.prod_pos fun p _ => zpow_pos (by exact_mod_cast p.prop.pos) _

theorem ratExponent_ofExponent (k : Nat.Primes →₀ ℤ) : ratExponent (ofExponent k) = k := by
  apply frequency_injective
  have hpos : ∀ p : Nat.Primes, ((p : ℕ) : ℝ) ^ (k p) ≠ 0 := fun p =>
    (zpow_pos (by exact_mod_cast p.prop.pos) _).ne'
  rw [frequency_ratExponent, abs_of_pos (by exact_mod_cast ofExponent_pos k), ofExponent,
    Finsupp.prod, Rat.cast_prod, Real.log_prod (fun p _ => by push_cast; exact hpos p),
    frequency_eq_sum, Finsupp.sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  push_cast
  rw [Real.log_zpow]

theorem ofExponent_ratExponent {q : ℚ} (hq : 0 < q) : ofExponent (ratExponent q) = q := by
  have h := frequency_ratExponent (ofExponent (ratExponent q))
  rw [ratExponent_ofExponent, frequency_ratExponent,
    abs_of_pos (by exact_mod_cast hq : (0 : ℝ) < q),
    abs_of_pos (by exact_mod_cast ofExponent_pos _ : (0 : ℝ) < ofExponent (ratExponent q))] at h
  exact_mod_cast (Real.log_injOn_pos (by simpa using ofExponent_pos (ratExponent q))
    (by simpa using hq) h.symm)

/-- **THEOREM** (the positive rationals are the free abelian group on the primes). The exponent
vector `p ↦ v_p(q)` is a group isomorphism from `(ℚ>0, ×)` to `(Nat.Primes →₀ ℤ, +)`. Both
directions are obtained from the injectivity of the tone `Σ k_p log p` (`frequency_injective`):
rational independence of the `log p` is unique factorisation. -/
def ratExponentEquiv : {q : ℚ // 0 < q} ≃* Multiplicative (Nat.Primes →₀ ℤ) where
  toFun q := Multiplicative.ofAdd (ratExponent q)
  invFun k := ⟨ofExponent (Multiplicative.toAdd k), ofExponent_pos _⟩
  left_inv q := Subtype.ext (ofExponent_ratExponent q.prop)
  right_inv k := by simp [ratExponent_ofExponent]
  map_mul' q r := by
    simp [ratExponent_mul q.prop.ne' r.prop.ne', ofAdd_add]

/-! ## The rationals as characters of the whole -/

/-- **THEOREM** (distinct exponent vectors give distinct observables). If `primeChar k` and
`primeChar l` agree as functions on the whole, then `k = l`. The proof reads both along the flow
and uses only that the tone `Σ k_p log p` determines `k`: injectivity of `primeChar` IS unique
factorisation, in the form of the rational independence of the `log p`. -/
theorem primeChar_injective : Function.Injective primeChar := by
  intro k l h
  have hsub : primeChar (k - l) = 1 := by
    have := primeChar_add (k - l) l
    rw [sub_add_cancel, h] at this
    have h1 : 1 * primeChar l = primeChar (k - l) * primeChar l := (one_mul _).trans this
    exact (mul_right_cancel h1).symm
  by_contra hkl
  have hf : frequency (k - l) ≠ 0 := frequency_ne_zero (sub_ne_zero.mpr hkl)
  have := congrArg (fun χ => ((χ (primeFlow (Real.pi / frequency (k - l))) : Circle) : ℂ)) hsub
  simp only [primeChar_flow, Pi.one_apply, Circle.coe_one] at this
  rw [show (((Real.pi / frequency (k - l) : ℝ) : ℂ) * (frequency (k - l) : ℂ)) = Real.pi by
    push_cast; field_simp [Complex.ofReal_ne_zero.mpr hf], mul_comm, Complex.exp_pi_mul_I] at this
  norm_num at this

/-- The character of a positive rational: `ratChar q = primeChar (p ↦ v_p(q))`. -/
def ratChar (q : ℚ) : PrimeTorus → Circle := primeChar (ratExponent q)

/-- **THEOREM** (item 1). Along the flow the character of a positive rational `q` reads
`exp(i t log q) = q^{it}`. -/
theorem ratChar_flow {q : ℚ} (hq : 0 < q) (t : ℝ) :
    (ratChar q (primeFlow t) : ℂ) = Complex.exp (Complex.I * (t * Real.log q)) ∧
      (ratChar q (primeFlow t) : ℂ) = ((q : ℝ) : ℂ) ^ ((t : ℂ) * Complex.I) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have h1 : (ratChar q (primeFlow t) : ℂ) = Complex.exp (Complex.I * (t * Real.log q)) := by
    rw [ratChar, primeChar_flow, frequency_ratExponent, abs_of_pos hq']
  refine ⟨h1, h1.trans ?_⟩
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hq'.ne'), ← Complex.ofReal_log hq'.le]
  ring_nf

/-- **THEOREM** (item 2, multiplicative). `ratChar (q r) = ratChar q · ratChar r` for nonzero
rationals. -/
theorem ratChar_mul {q r : ℚ} (hq : q ≠ 0) (hr : r ≠ 0) :
    ratChar (q * r) = ratChar q * ratChar r := by
  rw [ratChar, ratExponent_mul hq hr, primeChar_add]; rfl

theorem ratChar_one : ratChar 1 = 1 := by rw [ratChar, ratExponent_one, primeChar_zero]

/-- **THEOREM** (item 2, injective). Distinct positive rationals give distinct observables of the
whole. This is `primeChar_injective` composed with unique factorisation (`ratExponentEquiv`). -/
theorem ratChar_injOn : Set.InjOn ratChar {q : ℚ | 0 < q} := by
  intro q hq r hr h
  rw [← ofExponent_ratExponent hq, ← ofExponent_ratExponent hr, primeChar_injective h]

/-- The character map as a group homomorphism from `ℚ>0` into the functions on the whole. -/
def ratCharHom : {q : ℚ // 0 < q} →* (PrimeTorus → Circle) where
  toFun q := ratChar q
  map_one' := ratChar_one
  map_mul' q r := ratChar_mul q.prop.ne' r.prop.ne'

theorem ratCharHom_injective : Function.Injective ratCharHom := fun q r h =>
  Subtype.ext (ratChar_injOn q.prop r.prop h)

end

end Unification.PrimeDuality
