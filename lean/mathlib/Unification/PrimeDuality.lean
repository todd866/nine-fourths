import Unification.Folds
import Unification.PrimeOrbitStates

/-!
# Prime duality: arithmetic is the character group of the oscillator whole

The whole is the torus of prime phases `TimeInfiniteD.PrimeTorus`, with history
`TimeInfiniteD.primeFlow` (phase `t · log p` on the circle of each prime; `t` is a label along the
history, not a time). Its continuous characters are the lower-dimensional logic. This module proves
that they are exactly the positive rationals, that a finite cut keeps exactly the rationals built
from its primes, and that the integers are an orthonormal family of observables of the whole.

**THEOREMS.**
* `ratExponentEquiv`: `q ↦ (p ↦ v_p(q))` is a group isomorphism `ℚ>0 ≃* (Nat.Primes →₀ ℤ)`.
  Both directions come from `frequency_injective`, the rational independence of the `log p`.
* `primeChar k x = exp(i Σ k_p x_p)` and `ratChar q = primeChar (v(q))`. Along the flow
  `ratChar q` reads `exp(i t log q) = q^{it}` (`ratChar_flow`). It is multiplicative in `q`
  (`ratChar_mul`, `ratCharHom`) and injective on `ℚ>0` (`ratChar_injOn`, `primeChar_injective`).
  The injectivity proof reads two characters along the flow and uses only that the tone
  `Σ k_p log p` fixes `k`: injectivity of the characters IS unique factorisation.
* `isCharacter_iff`, `isCharacter_iff_rat` (surjectivity, proved): every continuous character of
  the whole is `ratChar q` for exactly one positive rational `q`. Proof by Haar orthogonality and
  Stone–Weierstrass. So `ℚ>0` is the Pontryagin dual of the whole.
* `primeChar_factors_iff`, `ratChar_factors_iff` (contravariance): `ratChar q` factors through the
  collapse `cutProj s` onto a finite set of primes exactly when every prime of `q` lies in `s`.
  The factor is a continuous character of the cut, and along the flow it reads the cut's own
  `Folds.cutReading` (`primeChar_factor_character`). The collapse identifies distinct states
  (`cutProj_not_injective`). A projection of the whole is dual to the inclusion of the subgroup
  of rationals supported on the cut.
* `flow_orthogonal`, `flow_orthogonal_rat`, `haar_orthonormal` (orthogonality): the long-label mean
  of `χ_m · conj χ_n` along the history is `1` if `m = n` and `0` otherwise, and the Haar integral
  agrees (`TimeInfiniteD.primeFlow_uniform_haar`).
* `zetaObs_flow`, `zetaObs_tendsto`: the Boltzmann-weighted observable
  `Σ_{n ≤ N} n^{-β} ratChar (1/n)` reads `Σ_{n ≤ N} n^{-(β+it)}` along the flow, and for `β > 1`
  these readings converge to `ζ(β + it)`. Nothing is stated about `β ≤ 1` or about zeros.
* `rotation_eq_ratChar`, `evolve_eq_ratChar`, `truncated_signal_reading`, `signal_mode_mean`
  (join to the Hilbert side, `PrimeOrbitStates`): the unitary evolution of the prime-power Hilbert
  state turns mode `n` by `ratChar (1/n)` read along the flow; its truncated autocorrelation is the
  reading of an observable of the whole; and orthogonality of the characters recovers the weight
  `Λ(m)/m^σ` of each mode from that autocorrelation.
* `prime_duality`: (a)–(d) above in one statement.

**READING** (not proved here). Quantum mechanics studies the dimensional changes of the whole;
number theory is its lower-dimensional logic. The duality is the precise form of their lining up:
a dimensional collapse of the whole (a cut) is dual to a restriction of the arithmetic, and the
arithmetic objects are the orthonormal observables of the oscillator. The sign `q ↔ 1/q` that
appears in `n^{-it}` is the contravariance of the character pairing.
-/

namespace Unification.PrimeDuality

open TimeInfiniteD TimeLineHull MeasureTheory Filter Set
open scoped BigOperators Topology InnerProductSpace

noncomputable section

local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-! ## Characters indexed by exponent vectors -/

/-- The observable of the whole indexed by an integer exponent vector `k`: the phase
`Σ k_p x_p` placed on the unit circle. -/
def primeChar (k : Nat.Primes →₀ ℤ) (x : PrimeTorus) : Circle :=
  AddCircle.toCircle (combinationPhase k x)

theorem combinationPhase_primeFlow (k : Nat.Primes →₀ ℤ) (t : ℝ) :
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
  rw [primeChar, combinationPhase_primeFlow, toCircle_coe, mul_comm, Complex.ofReal_mul]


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

/-- The character of a rational: `ratChar q = primeChar (p ↦ v_p(q))`. For `q ≠ 0` it depends
only on `|q|`; the statements below take `q > 0` or `q ≠ 0`. -/
def ratChar (q : ℚ) : PrimeTorus → Circle := primeChar (ratExponent q)

/-- **THEOREM**. Along the flow the character of a positive rational `q` reads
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

/-- **THEOREM** (multiplicative). `ratChar (q r) = ratChar q · ratChar r` for nonzero
rationals. -/
theorem ratChar_mul {q r : ℚ} (hq : q ≠ 0) (hr : r ≠ 0) :
    ratChar (q * r) = ratChar q * ratChar r := by
  rw [ratChar, ratExponent_mul hq hr, primeChar_add]; rfl

theorem ratChar_one : ratChar 1 = 1 := by rw [ratChar, ratExponent_one, primeChar_zero]

/-- **THEOREM** (injective). Distinct positive rationals give distinct observables of the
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

/-! ## Contravariance: a cut keeps exactly the arithmetic supported on it -/

/-- The projection of the whole onto the circles of a finite set of primes: a dimensional
collapse that identifies every pair of states agreeing on `s`. -/
def cutProj (s : Finset Nat.Primes) (x : PrimeTorus) : s → Phase := fun p => x p

/-- Along the flow the projection is the cut's reading. -/
theorem cutProj_flow (s : Finset Nat.Primes) (t : ℝ) :
    cutProj s (primeFlow t) = Folds.cutReading s t := rfl

/-- Extension of a state of the cut by phase zero off the cut. -/
def cutExtend (s : Finset Nat.Primes) (y : s → Phase) : PrimeTorus := fun p =>
  if h : p ∈ s then y ⟨p, h⟩ else 0

theorem combinationPhase_congr {k : Nat.Primes →₀ ℤ} {x y : PrimeTorus}
    (h : ∀ p ∈ k.support, x p = y p) : combinationPhase k x = combinationPhase k y :=
  Finset.sum_congr rfl fun p hp => by show k p • x p = k p • y p; rw [h p hp]

/-- **THEOREM** (contravariance). The observable `primeChar k` factors through the
collapse onto the cut `s` exactly when the support of `k` lies in `s`. When it does, the factor is
a continuous character of the cut (`primeChar_factor_character`). -/
theorem primeChar_factors_iff (k : Nat.Primes →₀ ℤ) (s : Finset Nat.Primes) :
    (∃ g : (s → Phase) → Circle, primeChar k = g ∘ cutProj s) ↔ k.support ⊆ s := by
  classical
  constructor
  · rintro ⟨g, hg⟩ p hp
    by_contra hps
    have hkp : (k p : ℝ) ≠ 0 := by exact_mod_cast Finsupp.mem_support_iff.mp hp
    let x : PrimeTorus := Pi.single p ((Real.pi / k p : ℝ) : Phase)
    have hproj : cutProj s x = cutProj s 0 := by
      funext q
      have : (q : Nat.Primes) ≠ p := fun h => hps (h ▸ q.prop)
      simp [cutProj, x, this]
    have h1 : primeChar k x = primeChar k 0 := by
      rw [hg, Function.comp_apply, Function.comp_apply, hproj]
    have hx : combinationPhase k x = (Real.pi : Phase) := by
      rw [combinationPhase, Finsupp.sum, Finset.sum_eq_single p]
      · simp only [x, Pi.single_eq_same]
        rw [← AddCircle.coe_zsmul, zsmul_eq_mul]
        congr 1
        field_simp
      · intro q _ hq
        simp [x, hq]
      · intro h; exact absurd hp h
    have h0 : primeChar k 0 = 1 := by
      simp [primeChar, combinationPhase]
    have := congrArg (fun z : Circle => (z : ℂ)) (h1.trans h0)
    simp only [primeChar, hx, toCircle_coe, Circle.coe_one] at this
    rw [Complex.exp_pi_mul_I] at this
    norm_num at this
  · intro hs
    refine ⟨fun y => primeChar k (cutExtend s y), funext fun x => ?_⟩
    simp only [Function.comp_apply, primeChar]
    congr 1
    refine combinationPhase_congr fun p hp => ?_
    simp [cutExtend, cutProj, hs hp]

/-- **THEOREM** (the cut's factor is a continuous character of the cut). -/
theorem primeChar_factor_character (k : Nat.Primes →₀ ℤ) {s : Finset Nat.Primes}
    (hs : k.support ⊆ s) :
    ∃ g : (s → Phase) → Circle, Continuous g ∧ (∀ y z, g (y + z) = g y * g z) ∧
      primeChar k = g ∘ cutProj s ∧ ∀ t, primeChar k (primeFlow t) = g (Folds.cutReading s t) := by
  classical
  have hext_cont : Continuous (cutExtend s) := continuous_pi fun p => by
    by_cases h : p ∈ s
    · simp only [cutExtend, h, dite_true]; exact continuous_apply _
    · simp only [cutExtend, h, dite_false]; exact continuous_const
  have hext_add : ∀ y z, cutExtend s (y + z) = cutExtend s y + cutExtend s z := by
    intro y z; funext p; by_cases h : p ∈ s <;> simp [cutExtend, h]
  have hfac : primeChar k = (fun y => primeChar k (cutExtend s y)) ∘ cutProj s := by
    funext x
    simp only [Function.comp_apply, primeChar]
    congr 1
    refine combinationPhase_congr fun p hp => ?_
    simp [cutExtend, cutProj, hs hp]
  refine ⟨fun y => primeChar k (cutExtend s y), (continuous_primeChar k).comp hext_cont,
    fun y z => by simp only [hext_add, primeChar_translate], hfac, fun t => ?_⟩
  rw [← cutProj_flow]
  exact congrFun hfac _

/-- The support of a rational's exponent vector is the set of primes dividing its numerator or
its denominator. -/
theorem mem_support_ratExponent {q : ℚ} (hq : q ≠ 0) (p : Nat.Primes) :
    p ∈ (ratExponent q).support ↔ (p : ℕ) ∣ q.num.natAbs ∨ (p : ℕ) ∣ q.den := by
  have hcop : Nat.Coprime q.num.natAbs q.den := q.reduced
  have hnum : q.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hq)
  have hfac : ∀ n : ℕ, n ≠ 0 → (n.factorization p ≠ 0 ↔ (p : ℕ) ∣ n) := fun n hn =>
    ⟨Nat.dvd_of_factorization_pos, fun h => (p.prop.factorization_pos_of_dvd hn h).ne'⟩
  have ha := hfac _ hnum
  have hb := hfac _ q.den_ne_zero
  have hab : ¬ ((p : ℕ) ∣ q.num.natAbs ∧ (p : ℕ) ∣ q.den) := fun h =>
    p.prop.ne_one (Nat.Coprime.eq_one_of_dvd (Nat.Coprime.coprime_dvd_left h.1 hcop) h.2)
  rw [Finsupp.mem_support_iff]
  change ((q.num.natAbs.factorization p : ℕ) : ℤ) - (q.den.factorization p : ℕ) ≠ 0 ↔ _
  by_cases h1 : (p : ℕ) ∣ q.num.natAbs <;> by_cases h2 : (p : ℕ) ∣ q.den
  · exact absurd ⟨h1, h2⟩ hab
  · have := ha.mpr h1; have := not_not.mp (mt hb.mp h2); simp [h1]; omega
  · have := hb.mpr h2; have := not_not.mp (mt ha.mp h1); simp [h2]; omega
  · have := not_not.mp (mt ha.mp h1); have := not_not.mp (mt hb.mp h2); simp [h1, h2]; omega

/-- **THEOREM** (rational form). The observable of a nonzero rational `q` factors through
the collapse onto `s` exactly when every prime dividing its numerator or denominator lies in `s`. -/
theorem ratChar_factors_iff {q : ℚ} (hq : q ≠ 0) (s : Finset Nat.Primes) :
    (∃ g : (s → Phase) → Circle, ratChar q = g ∘ cutProj s) ↔
      ∀ p : Nat.Primes, ((p : ℕ) ∣ q.num.natAbs ∨ (p : ℕ) ∣ q.den) → p ∈ s := by
  rw [ratChar, primeChar_factors_iff]
  exact ⟨fun h p hp => h ((mem_support_ratExponent hq p).mpr hp),
    fun h p hp => h p ((mem_support_ratExponent hq p).mp hp)⟩

/-! ## Orthogonality: the integers are an orthonormal family of observables -/

theorem primeChar_neg (k : Nat.Primes →₀ ℤ) (x : PrimeTorus) :
    primeChar (-k) x = (primeChar k x)⁻¹ := by
  have h := congrFun (primeChar_add (-k) k) x
  rw [neg_add_cancel, primeChar_zero] at h
  exact (eq_inv_of_mul_eq_one_left h.symm)

/-- `χ_k · conj χ_l = χ_{k-l}` pointwise. -/
theorem primeChar_mul_conj (k l : Nat.Primes →₀ ℤ) (x : PrimeTorus) :
    (primeChar k x : ℂ) * starRingEnd ℂ (primeChar l x) = primeChar (k - l) x := by
  rw [← Circle.coe_inv_eq_conj, ← primeChar_neg, ← Circle.coe_mul, sub_eq_add_neg,
    primeChar_add, Pi.mul_apply]

/-- **THEOREM** (orthogonality along the flow). The long-label mean of
`χ_k · conj χ_l` along the history of the whole is `1` if `k = l` and `0` otherwise. -/
theorem flow_orthogonal (k l : Nat.Primes →₀ ℤ) :
    Tendsto (fun T => timeAvg (fun t => (primeChar k (primeFlow t) : ℂ) *
        starRingEnd ℂ (primeChar l (primeFlow t))) T) atTop
      (𝓝 (if k = l then 1 else 0)) := by
  have h := tendsto_timeAvg_exp (frequency (k - l))
  have hif : (frequency (k - l) = 0) ↔ k = l := by
    rw [← sub_eq_zero (a := k)]
    exact ⟨fun h0 => frequency_injective (h0.trans (by simp [frequency_eq_sum])),
      fun h0 => by rw [h0]; simp [frequency_eq_sum]⟩
  simp only [hif] at h
  refine h.congr fun T => ?_
  congr 1
  funext t
  rw [primeChar_mul_conj, primeChar_flow, mul_comm (t : ℂ)]

/-- **THEOREM** (rational form). For positive rationals `m, n` the mean of
`m^{it} · conj n^{it}` along the flow is `1` if `m = n` and `0` otherwise. -/
theorem flow_orthogonal_rat {m n : ℚ} (hm : 0 < m) (hn : 0 < n) :
    Tendsto (fun T => timeAvg (fun t => (ratChar m (primeFlow t) : ℂ) *
        starRingEnd ℂ (ratChar n (primeFlow t))) T) atTop
      (𝓝 (if m = n then 1 else 0)) := by
  have h := flow_orthogonal (ratExponent m) (ratExponent n)
  have hiff : ratExponent m = ratExponent n ↔ m = n :=
    ⟨fun h => by rw [← ofExponent_ratExponent hm, ← ofExponent_ratExponent hn, h],
      fun h => h ▸ rfl⟩
  simpa only [hiff, ratChar] using h

/-- The character as a continuous complex observable. -/
def primeCharC (k : Nat.Primes →₀ ℤ) : C(PrimeTorus, ℂ) :=
  ⟨fun x => (primeChar k x : ℂ), continuous_subtype_val.comp (continuous_primeChar k)⟩

theorem integrable_cont (f : C(PrimeTorus, ℂ)) : Integrable f primeHaar :=
  ⟨f.continuous.aestronglyMeasurable,
    HasFiniteIntegral.of_bounded (C := ‖f‖) (ae_of_all _ f.norm_coe_le_norm)⟩

/-- **THEOREM** (Haar form). `∫ χ_k · conj χ_l d(Haar) = δ_{kl}`. Obtained from the
orbit mean `flow_orthogonal` and unique ergodicity of the flow (`primeFlow_uniform_haar`): the
two limits of the same orbit average agree. -/
theorem haar_orthonormal (k l : Nat.Primes →₀ ℤ) :
    ∫ x, (primeChar k x : ℂ) * starRingEnd ℂ (primeChar l x) ∂primeHaar =
      if k = l then 1 else 0 := by
  have hu := (primeFlow_uniform_haar (primeCharC (k - l))).tendsto_at 0
  have ho := flow_orthogonal k l
  simp only [primeCharC, ContinuousMap.coe_mk, zero_add] at hu
  simp only [primeChar_mul_conj] at ho ⊢
  exact tendsto_nhds_unique hu ho

/-! ## Surjectivity: every continuous character is a `primeChar` -/

theorem primeCharC_add (k l : Nat.Primes →₀ ℤ) :
    primeCharC (k + l) = primeCharC k * primeCharC l := by
  ext x; simp [primeCharC, primeChar_add]

private theorem span_primeChars :
    (Submodule.span ℂ (range primeCharC)).topologicalClosure = ⊤ := by
  classical
  let A : StarSubalgebra ℂ C(PrimeTorus, ℂ) := {
    toSubalgebra := Algebra.adjoin ℂ (range primeCharC)
    star_mem' := by
      change Algebra.adjoin ℂ (range primeCharC) ≤ star (Algebra.adjoin ℂ (range primeCharC))
      apply Algebra.adjoin_le
      rintro _ ⟨k, rfl⟩
      refine Algebra.subset_adjoin ⟨-k, ?_⟩
      ext x
      simp only [primeCharC, ContinuousMap.coe_mk, ContinuousMap.star_apply, primeChar_neg,
        Circle.coe_inv_eq_conj]
      rfl }
  have hspan : A.toSubalgebra.toSubmodule = Submodule.span ℂ (range primeCharC) := by
    apply Algebra.adjoin_eq_span_of_subset
    refine .trans (fun x => Submonoid.closure_induction (fun _ => id) ⟨0, ?_⟩ ?_)
      Submodule.subset_span
    · ext x
      simp [primeCharC, primeChar_zero]
    · rintro _ _ _ _ ⟨k, rfl⟩ ⟨l, rfl⟩
      exact ⟨k + l, primeCharC_add k l⟩
  rw [← hspan]
  apply congr_arg (fun B : StarSubalgebra ℂ C(PrimeTorus, ℂ) => B.toSubalgebra.toSubmodule)
    (ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A ?_)
  intro x y hxy
  obtain ⟨p, hp⟩ := Function.ne_iff.mp hxy
  let k := Finsupp.single p (1 : ℤ)
  refine ⟨_, ⟨primeCharC k, Algebra.subset_adjoin ⟨k, rfl⟩, rfl⟩, ?_⟩
  intro he
  apply hp
  apply AddCircle.injective_toCircle Real.two_pi_pos.ne'
  apply Circle.coe_inj.mp
  simpa [k, primeCharC, primeChar, combinationPhase, Finsupp.sum_single_index] using he

/-- A continuous character of the whole. -/
def IsCharacter (χ : PrimeTorus → Circle) : Prop :=
  Continuous χ ∧ ∀ x y, χ (x + y) = χ x * χ y

theorem isCharacter_primeChar (k : Nat.Primes →₀ ℤ) : IsCharacter (primeChar k) :=
  ⟨continuous_primeChar k, primeChar_translate k⟩

/-- A nontrivial continuous character has Haar mean zero. -/
private theorem integral_nontrivial {ψ : PrimeTorus → Circle} (hψ : IsCharacter ψ)
    (hne : ψ ≠ 1) : ∫ x, (ψ x : ℂ) ∂primeHaar = 0 := by
  obtain ⟨a, ha⟩ := Function.ne_iff.mp hne
  have h := integral_add_left_eq_self (μ := primeHaar) (fun x => (ψ x : ℂ)) a
  simp only [hψ.2, Circle.coe_mul, integral_const_mul] at h
  have ha' : (ψ a : ℂ) - 1 ≠ 0 := fun h0 => ha (Circle.coe_inj.mp (by simpa [sub_eq_zero] using h0))
  have : ((ψ a : ℂ) - 1) * ∫ x, (ψ x : ℂ) ∂primeHaar = 0 := by rw [sub_mul, h, one_mul, sub_self]
  exact (mul_eq_zero.mp this).resolve_left ha'

/-- **THEOREM** (surjectivity: the duality is complete). Every continuous character of the whole
is `primeChar k` for exactly one integer exponent vector `k`. Proof: if `χ` were none of them,
`χ · conj χ_k` would be a nontrivial character for every `k`, so `χ` would be Haar-orthogonal to
every `χ_k` and hence, by Stone–Weierstrass, to every continuous function, including `χ`. -/
theorem isCharacter_iff (χ : PrimeTorus → Circle) :
    IsCharacter χ ↔ ∃! k, χ = primeChar k := by
  refine ⟨fun hχ => ?_, fun ⟨k, hk, _⟩ => hk ▸ isCharacter_primeChar k⟩
  refine existsUnique_of_exists_of_unique ?_ fun k l hk hl => primeChar_injective (hk ▸ hl)
  by_contra hnone
  push Not at hnone
  let χC : C(PrimeTorus, ℂ) := ⟨fun x => (χ x : ℂ), continuous_subtype_val.comp hχ.1⟩
  -- `χ` is orthogonal to every character
  have horth : ∀ k, ∫ x, χC x * starRingEnd ℂ (primeCharC k x) ∂primeHaar = 0 := by
    intro k
    let ψ : PrimeTorus → Circle := fun x => χ x * (primeChar k x)⁻¹
    have hψ : IsCharacter ψ := ⟨hχ.1.mul ((continuous_primeChar k).inv),
      fun x y => by
        simp only [ψ, hχ.2, primeChar_translate, mul_inv]; exact mul_mul_mul_comm _ _ _ _⟩
    have hne : ψ ≠ 1 := by
      intro h1
      apply hnone k
      funext x
      have := congrFun h1 x
      simp only [ψ, Pi.one_apply, mul_inv_eq_one] at this
      exact this
    have := integral_nontrivial hψ hne
    simp only [ψ, χC, primeCharC, ContinuousMap.coe_mk, Circle.coe_mul,
      Circle.coe_inv_eq_conj] at this ⊢
    exact this
  -- hence to every element of the span
  have hspan : ∀ g ∈ Submodule.span ℂ (range primeCharC),
      ∫ x, χC x * starRingEnd ℂ (g x) ∂primeHaar = 0 := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem f hf => obtain ⟨k, rfl⟩ := hf; exact horth k
    | zero => simp
    | add f g _ _ hf hg =>
      simp only [ContinuousMap.add_apply, map_add, mul_add]
      rw [integral_add, hf, hg, add_zero]
      · exact integrable_cont (χC * star f)
      · exact integrable_cont (χC * star g)
    | smul c f _ hf =>
      simp only [ContinuousMap.smul_apply, smul_eq_mul, map_mul, mul_left_comm (χC _)]
      rw [integral_const_mul, hf, mul_zero]
  -- approximate `χ` itself
  have hd : χC ∈ closure (Submodule.span ℂ (range primeCharC) : Set C(PrimeTorus, ℂ)) := by
    rw [← Submodule.topologicalClosure_coe, span_primeChars]; trivial
  obtain ⟨g, hg, hχg⟩ := Metric.mem_closure_iff.mp hd (1/2) (by norm_num)
  have hone : ∫ x, χC x * starRingEnd ℂ (χC x) ∂primeHaar = 1 := by
    have : ∀ x, χC x * starRingEnd ℂ (χC x) = 1 := fun x => by
      simp [χC, ← Circle.coe_inv_eq_conj]
    simp [this]
  have hdiff : ‖∫ x, χC x * starRingEnd ℂ (χC x) ∂primeHaar -
      ∫ x, χC x * starRingEnd ℂ (g x) ∂primeHaar‖ ≤ dist χC g := by
    have hs := integral_sub (integrable_cont (χC * star χC)) (integrable_cont (χC * star g))
    simp only [ContinuousMap.mul_apply, ContinuousMap.star_apply, Complex.star_def] at hs
    rw [← hs]
    have hb : ∀ x, ‖χC x * starRingEnd ℂ (χC x) - χC x * starRingEnd ℂ (g x)‖ ≤ dist χC g := by
      intro x
      rw [← mul_sub, norm_mul, ← map_sub, Complex.norm_conj]
      have h1 : ‖χC x‖ = 1 := by simp [χC]
      rw [h1, one_mul, ← dist_eq_norm]
      exact ContinuousMap.dist_apply_le_dist x
    simpa using norm_integral_le_of_norm_le_const (μ := primeHaar) (ae_of_all _ hb)
  rw [hone, hspan g hg, sub_zero, norm_one] at hdiff
  linarith

/-- **THEOREM** (Pontryagin duality for the whole, rational form). The continuous characters of
the torus of prime phases are exactly the `ratChar q`, `q` a positive rational, each once. -/
theorem isCharacter_iff_rat (χ : PrimeTorus → Circle) :
    IsCharacter χ ↔ ∃! q : {q : ℚ // 0 < q}, χ = ratChar q := by
  rw [isCharacter_iff]
  constructor
  · rintro ⟨k, rfl, hk⟩
    refine ⟨⟨ofExponent k, ofExponent_pos k⟩, by simp [ratChar, ratExponent_ofExponent], ?_⟩
    rintro ⟨q, hq⟩ h
    apply Subtype.ext
    simp only
    rw [← ofExponent_ratExponent hq, primeChar_injective h]
  · rintro ⟨q, rfl, hq⟩
    exact ⟨ratExponent q, rfl, fun k hk => (primeChar_injective hk).symm⟩

/-! ## Dirichlet polynomials are observables of the whole -/

/-- The term `n^{-β} n^{-it}` is the reading along the flow of `n^{-β} · ratChar (1/n)`. -/
theorem term_reading {n : ℕ} (hn : 0 < n) (β t : ℝ) :
    (((n : ℝ) ^ (-β) : ℝ) : ℂ) * ratChar ((n : ℚ)⁻¹) (primeFlow t) =
      1 / (n : ℂ) ^ ((β : ℂ) + t * Complex.I) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hq : (0 : ℚ) < (n : ℚ)⁻¹ := by positivity
  rw [(ratChar_flow hq t).1, Real.rpow_def_of_pos hn',
    Complex.cpow_def_of_ne_zero (by exact_mod_cast hn.ne'), ← Complex.ofReal_natCast,
    ← Complex.ofReal_log hn'.le, one_div, ← Complex.exp_neg, Complex.ofReal_exp,
    ← Complex.exp_add]
  congr 1
  push_cast
  rw [Real.log_inv]
  push_cast
  ring

/-- The observable `Σ_{n ≤ N} n^{-β} · ratChar (1/n)` of the whole: the Boltzmann-weighted
characters of the first `N` positive integers, with `β` the inverse temperature. -/
def zetaObs (β : ℝ) (N : ℕ) (x : PrimeTorus) : ℂ :=
  ∑ n ∈ Finset.range N, ((((n + 1 : ℕ) : ℝ) ^ (-β) : ℝ) : ℂ) * ratChar (((n + 1 : ℕ) : ℚ)⁻¹) x

/-- **THEOREM**. Read along the flow at label `t`, `zetaObs β N` is the partial sum
`Σ_{n=1}^{N} n^{-(β + it)}` of ζ. -/
theorem zetaObs_flow (β : ℝ) (N : ℕ) (t : ℝ) :
    zetaObs β N (primeFlow t) =
      ∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1) ^ ((β : ℂ) + t * Complex.I) := by
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [term_reading (Nat.succ_pos n)]
  push_cast
  rfl

/-- **THEOREM** (the limit on the cold side). For `β > 1` the readings of `zetaObs β N`
along the flow converge to `ζ(β + it)` as `N → ∞`. Nothing is claimed for `β ≤ 1`. -/
theorem zetaObs_tendsto {β : ℝ} (hβ : 1 < β) (t : ℝ) :
    Tendsto (fun N => zetaObs β N (primeFlow t)) atTop
      (𝓝 (riemannZeta ((β : ℂ) + t * Complex.I))) := by
  have hre : 1 < ((β : ℂ) + t * Complex.I).re := by simpa using hβ
  have hs : Summable fun n : ℕ => 1 / ((n : ℂ) + 1) ^ ((β : ℂ) + t * Complex.I) := by
    have := (summable_nat_add_iff 1).mpr (Complex.summable_one_div_nat_cpow.mpr hre)
    simpa using this
  simp only [zetaObs_flow]
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hre]
  exact hs.hasSum.tendsto_sum_nat

/-! ## Join to the Hilbert side: the evolution is diagonal in the characters -/

/-- **THEOREM**. The phase `PrimeOrbitStates.rotation t n` by which the Hilbert evolution
turns mode `n ≥ 1` is the character of `1/n` read along the flow of the whole. -/
theorem rotation_eq_ratChar {n : ℕ} (hn : 0 < n) (t : ℝ) :
    PrimeOrbitStates.rotation t n = ratChar ((n : ℚ)⁻¹) (primeFlow t) := by
  have hq : (0 : ℚ) < (n : ℚ)⁻¹ := by positivity
  rw [(ratChar_flow hq t).1, PrimeOrbitStates.rotation]
  congr 1
  push_cast
  rw [Real.log_inv]
  push_cast
  ring

/-- **THEOREM**. The unitary evolution `PrimeOrbitStates.evolve t` of the Hilbert state
acts on mode `n ≥ 1` by the reading of `ratChar (1/n)` along the flow of the whole. -/
theorem evolve_eq_ratChar (t : ℝ) (x : PrimeOrbitStates.State) {n : ℕ} (hn : 0 < n) :
    PrimeOrbitStates.evolve t x n = (ratChar ((n : ℚ)⁻¹) (primeFlow t) : ℂ) • x n := by
  rw [← rotation_eq_ratChar hn]
  rfl

/-- The observable of the whole whose reading is the Hilbert autocorrelation of the truncated
prime-power state: `Σ_{1 ≤ n < N} w_σ(n) · ratChar (1/n)`, with `w_σ(n) = Λ(n)/n^σ`. -/
def signalObs (σ : ℝ) (N : ℕ) (x : PrimeTorus) : ℂ :=
  ∑ n ∈ Finset.range N, (PrimeOrbitStates.weight σ n : ℂ) * ratChar ((n : ℚ)⁻¹) x

/-- **THEOREM**. The Hilbert autocorrelation `⟪ψ_N, U_t ψ_N⟫` of the truncated state of
`PrimeOrbitStates` is the reading along the flow of the observable `signalObs σ N` of the whole. -/
theorem truncated_signal_reading (σ : ℝ) (N : ℕ) (t : ℝ) :
    ⟪PrimeOrbitStates.truncated σ N, PrimeOrbitStates.evolve t (PrimeOrbitStates.truncated σ N)⟫_ℂ
      = signalObs σ N (primeFlow t) := by
  rw [PrimeOrbitStates.truncated_signal]
  refine Finset.sum_congr rfl fun n _ => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [PrimeOrbitStates.weight]
  · rw [rotation_eq_ratChar hn, mul_comm]

/-- **THEOREM** (the quantum spectrum is read by orthogonality). The long-label mean of
the Hilbert autocorrelation against `conj ratChar (1/m)` recovers the weight of mode `m`:
`w_σ(m)` if `1 ≤ m < N`, and `0` for every other `m ≥ 1`. The characters of the whole are the
orthonormal family that diagonalises the Hilbert evolution. -/
theorem signal_mode_mean (σ : ℝ) (N : ℕ) {m : ℕ} (hm : 0 < m) :
    Tendsto (fun T => timeAvg (fun t =>
        ⟪PrimeOrbitStates.truncated σ N,
          PrimeOrbitStates.evolve t (PrimeOrbitStates.truncated σ N)⟫_ℂ *
        starRingEnd ℂ (ratChar ((m : ℚ)⁻¹) (primeFlow t))) T) atTop
      (𝓝 (if m < N then (PrimeOrbitStates.weight σ m : ℂ) else 0)) := by
  simp only [truncated_signal_reading, signalObs, Finset.sum_mul]
  have hint : ∀ n T, IntervalIntegrable (fun t => (PrimeOrbitStates.weight σ n : ℂ) *
      ratChar ((n : ℚ)⁻¹) (primeFlow t) * starRingEnd ℂ (ratChar ((m : ℚ)⁻¹) (primeFlow t)))
      volume 0 T := fun n T => by
    apply Continuous.intervalIntegrable
    have hc : ∀ q, Continuous fun t => (ratChar q (primeFlow t) : ℂ) := fun q =>
      continuous_subtype_val.comp ((continuous_primeChar _).comp
        (continuous_pi fun p => (AddCircle.continuous_mk' _).comp
          (continuous_id.mul continuous_const)))
    exact (continuous_const.mul (hc _)).mul (Complex.continuous_conj.comp (hc _))
  have hsum : (fun T => timeAvg (fun t => ∑ n ∈ Finset.range N, (PrimeOrbitStates.weight σ n : ℂ) *
      ratChar ((n : ℚ)⁻¹) (primeFlow t) * starRingEnd ℂ (ratChar ((m : ℚ)⁻¹) (primeFlow t))) T) =
      fun T => ∑ n ∈ Finset.range N, timeAvg (fun t => (PrimeOrbitStates.weight σ n : ℂ) *
        ratChar ((n : ℚ)⁻¹) (primeFlow t) * starRingEnd ℂ (ratChar ((m : ℚ)⁻¹) (primeFlow t))) T := by
    funext T
    exact timeAvg_sum _ _ _ fun n _ => hint n T
  rw [hsum]
  have hterm : ∀ n ∈ Finset.range N, Tendsto (fun T => timeAvg (fun t =>
      (PrimeOrbitStates.weight σ n : ℂ) * ratChar ((n : ℚ)⁻¹) (primeFlow t) *
        starRingEnd ℂ (ratChar ((m : ℚ)⁻¹) (primeFlow t))) T) atTop
      (𝓝 (if n = m then (PrimeOrbitStates.weight σ m : ℂ) else 0)) := by
    intro n _
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hm0 : (0 : ℕ) ≠ m := hm.ne
      simp only [PrimeOrbitStates.weight, ArithmeticFunction.map_zero, zero_div,
        Complex.ofReal_zero, zero_mul, hm0, ↓reduceIte]
      exact tendsto_const_nhds.congr fun T => by simp [timeAvg]
    have h := (flow_orthogonal_rat (m := (n : ℚ)⁻¹) (n := (m : ℚ)⁻¹) (by positivity)
      (by positivity)).const_mul (PrimeOrbitStates.weight σ n : ℂ)
    have hiff : ((n : ℚ)⁻¹ = (m : ℚ)⁻¹) ↔ n = m := by
      rw [inv_inj, Nat.cast_inj]
    simp only [hiff] at h
    refine (h.congr fun T => ?_).trans (by split_ifs with h1 <;> simp [h1])
    rw [← TimeLineFourth.timeAvg_const_mul]
    congr 1
    funext t
    ring
  refine (tendsto_finsetSum _ hterm).trans ?_
  rw [Finset.sum_ite_eq' (Finset.range N) m]
  simp [Finset.mem_range]

/-- **THEOREM** (the cut is a collapse). The projection onto any finite set of primes identifies
distinct states of the whole: it is not injective. -/
theorem cutProj_not_injective (s : Finset Nat.Primes) : ¬ Function.Injective (cutProj s) := by
  classical
  obtain ⟨n, hn, hp⟩ := Nat.exists_infinite_primes ((s.image Subtype.val).sup id + 1)
  let p : Nat.Primes := ⟨n, hp⟩
  have hps : p ∉ s := by
    intro h
    have : n ≤ (s.image Subtype.val).sup id := Finset.le_sup (f := id) (Finset.mem_image_of_mem _ h)
    omega
  intro hinj
  have hx : cutProj s (Pi.single p ((Real.pi : ℝ) : Phase)) = cutProj s 0 := by
    funext q
    have : (q : Nat.Primes) ≠ p := fun h => hps (h ▸ q.prop)
    simp [cutProj, this]
  have := congrFun (hinj hx) p
  simp only [Pi.single_eq_same, Pi.zero_apply] at this
  have hpi := (AddCircle.coe_eq_zero_iff (2 * Real.pi)).mp this
  obtain ⟨m, hm⟩ := hpi
  rw [zsmul_eq_mul] at hm
  have hm' : (m : ℝ) * 2 = 1 := by
    have := Real.pi_pos
    nlinarith [hm]
  have : (m : ℝ) * 2 = ((m * 2 : ℤ) : ℝ) := by push_cast; ring
  have h2 : (m * 2 : ℤ) = 1 := by exact_mod_cast this ▸ hm'
  omega

/-- **THEOREM** (the duality, in one statement). (a) `q ↦ (p ↦ v_p(q))` is a group isomorphism
`ℚ>0 ≃* ℤ^(primes)`; (b) the continuous characters of the whole are exactly the `ratChar q`,
each for one positive rational; (c) along the flow `ratChar q` reads `exp(i t log q)`;
(d) `ratChar q` factors through the collapse onto a finite cut `s` exactly when the primes
of `q` lie in `s`. -/
theorem prime_duality :
    Nonempty ({q : ℚ // 0 < q} ≃* Multiplicative (Nat.Primes →₀ ℤ)) ∧
    (∀ χ : PrimeTorus → Circle, IsCharacter χ ↔ ∃! q : {q : ℚ // 0 < q}, χ = ratChar q) ∧
    (∀ q : ℚ, 0 < q → ∀ t, (ratChar q (primeFlow t) : ℂ) =
      Complex.exp (Complex.I * (t * Real.log q))) ∧
    (∀ q : ℚ, 0 < q → ∀ s : Finset Nat.Primes,
      (∃ g : (s → Phase) → Circle, ratChar q = g ∘ cutProj s) ↔
        ∀ p : Nat.Primes, ((p : ℕ) ∣ q.num.natAbs ∨ (p : ℕ) ∣ q.den) → p ∈ s) :=
  ⟨⟨ratExponentEquiv⟩, isCharacter_iff_rat, fun _ hq t => (ratChar_flow hq t).1,
    fun _ hq s => ratChar_factors_iff hq.ne' s⟩

end

end Unification.PrimeDuality

#print axioms Unification.PrimeDuality.primeChar_flow
#print axioms Unification.PrimeDuality.primeChar_add
#print axioms Unification.PrimeDuality.primeChar_translate
#print axioms Unification.PrimeDuality.frequency_ratExponent
#print axioms Unification.PrimeDuality.ratExponentEquiv
#print axioms Unification.PrimeDuality.primeChar_injective
#print axioms Unification.PrimeDuality.ratChar_flow
#print axioms Unification.PrimeDuality.ratChar_mul
#print axioms Unification.PrimeDuality.ratChar_injOn
#print axioms Unification.PrimeDuality.ratCharHom_injective
#print axioms Unification.PrimeDuality.primeChar_factors_iff
#print axioms Unification.PrimeDuality.primeChar_factor_character
#print axioms Unification.PrimeDuality.ratChar_factors_iff
#print axioms Unification.PrimeDuality.cutProj_not_injective
#print axioms Unification.PrimeDuality.flow_orthogonal
#print axioms Unification.PrimeDuality.flow_orthogonal_rat
#print axioms Unification.PrimeDuality.haar_orthonormal
#print axioms Unification.PrimeDuality.isCharacter_iff
#print axioms Unification.PrimeDuality.isCharacter_iff_rat
#print axioms Unification.PrimeDuality.zetaObs_flow
#print axioms Unification.PrimeDuality.zetaObs_tendsto
#print axioms Unification.PrimeDuality.rotation_eq_ratChar
#print axioms Unification.PrimeDuality.evolve_eq_ratChar
#print axioms Unification.PrimeDuality.truncated_signal_reading
#print axioms Unification.PrimeDuality.signal_mode_mean
#print axioms Unification.PrimeDuality.prime_duality
