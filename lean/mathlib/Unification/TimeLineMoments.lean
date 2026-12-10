import Unification.TimeLineFourth
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Tactic.LinearCombination

/-!
# Every moment of the prime reading

The time average of `S_P(t) ^ k` converges for every `k`. Its limit is the average of
`(∑_{p ≤ P} cos θ_p) ^ k` over the torus of phases `θ_p ∈ ℝ / 2πℤ`, one circle for each prime
clock, with the product of the normalised Haar measures. Both sides expand over the same finite
set of words in the prime clocks and their signs, and on both sides a word survives exactly when
every prime is read as often with each sign. For odd `k` no word survives and the moment is `0`.

## REPORT

**THEOREM**. For every `P` and every `k` the time average of `S_P(t) ^ k` converges, and its limit
is the moment `torusMoment (primeClocks P) k`: the average of `(∑_{p ≤ P} cos θ_p) ^ k` over
`θ_p ∈ ℝ / 2πℤ` with the product of the normalised Haar measures.

Both sides equal `2⁻ᵏ` times the number of balanced words, those whose exponent vector is zero.

**THEOREM**. For odd `k` the moment is `0`.

**THEOREM**. For `k = 2` the moment is `π(P) / 2`, the limit of `TimeLineHull`. For `k = 4` it is
`3 · (π(P) / 2)² − (3/8) · π(P)`, the limit of `TimeLineFourth`. The counts are computed directly:
two balanced words for each clock, and `6 · (2π(P)² − π(P))` balanced four-letter words.

**BRIDGE** (Bohr–Jessen, 1930s). The limit distribution of a partial Euler product along a
vertical line exists and is the distribution of a product of independent phases.

**BRIDGE** (Kronecker–Weyl). The flow `t ↦ (t log p)_p` is equidistributed in the prime torus.

**BRIDGE** (Method of moments). Convergent moments determine a limit distribution.

**THESIS**. One time line, read through the prime clocks, is statistically a product of
independent circles, so a single dimension carries as many independent coordinates as there are
primes.
-/

namespace Unification.TimeLineMoments

open Unification.TimeLineHull
open scoped BigOperators
open MeasureTheory intervalIntegral Filter

noncomputable section

open Classical

instance fact_two_pi_pos : Fact (0 < (2 * Real.pi : ℝ)) := ⟨by positivity⟩

/-! ## Words in the prime clocks -/

/-- **DEFINITION**. A word of length `k`: each position carries a clock of `s` and a sign,
`true` for `+` and `false` for `−`. -/
abbrev Word (s : Finset ℕ) (k : ℕ) := Fin k → ↥s × Bool

/-- **DEFINITION**. The exponent vector of a word: for each prime, its number of plus signs minus
its number of minus signs. -/
def exponent (s : Finset ℕ) {k : ℕ} (w : Word s k) (p : ℕ) : ℤ :=
  ∑ i, if ((w i).1 : ℕ) = p then signZ ((w i).2) else 0

/-- **DEFINITION**. The signed frequency of a word: the sum of its signed clock frequencies. -/
def wordFreq {s : Finset ℕ} {k : ℕ} (w : Word s k) : ℝ :=
  ∑ i, (signZ ((w i).2) : ℝ) * Real.log ((w i).1)

/-- A product indexed by values that lie in `t`, grouped by value. -/
lemma prod_group {ι : Type*} [Fintype ι] {κ : Type*} [DecidableEq κ] (t : Finset κ)
    {v : ι → κ} (hv : ∀ i, v i ∈ t) {M : Type*} [CommMonoid M] (g : ι → κ → M) :
    ∏ i, g i (v i) = ∏ p ∈ t, ∏ i, if v i = p then g i p else 1 := by
  classical
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun i _ => ?_
  have h : (fun p => if v i = p then g i p else 1) =
      fun p => if p = v i then g i (v i) else 1 := by
    funext p
    rcases eq_or_ne (v i) p with h | h
    · simp [h]
    · have h' : p ≠ v i := fun hp => h hp.symm
      simp [h, h']
  rw [h, Finset.prod_ite_eq' t (v i) (fun _ => g i (v i))]
  simp [hv i]

/-- A sum indexed by values that lie in `t`, grouped by value. -/
lemma sum_group {ι : Type*} [Fintype ι] {κ : Type*} [DecidableEq κ] (t : Finset κ)
    {v : ι → κ} (hv : ∀ i, v i ∈ t) {M : Type*} [AddCommMonoid M] (g : ι → κ → M) :
    ∑ i, g i (v i) = ∑ p ∈ t, ∑ i, if v i = p then g i p else 0 := by
  classical
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : (fun p => if v i = p then g i p else 0) =
      fun p => if p = v i then g i (v i) else 0 := by
    funext p
    rcases eq_or_ne (v i) p with h | h
    · simp [h]
    · have h' : p ≠ v i := fun hp => h hp.symm
      simp [h, h']
  rw [h, Finset.sum_ite_eq' t (v i) (fun _ => g i (v i))]
  simp [hv i]

lemma wordFreq_eq (s : Finset ℕ) {k : ℕ} (w : Word s k) :
    wordFreq w = ∑ p ∈ s, (exponent s w p : ℝ) * Real.log p := by
  have hmem : ∀ i, ((w i).1 : ℕ) ∈ s := fun i => (w i).1.property
  have h1 : wordFreq w = ∑ p ∈ s, ∑ i, if ((w i).1 : ℕ) = p then
      (signZ ((w i).2) : ℝ) * Real.log p else 0 := by
    rw [wordFreq, sum_group s hmem (fun i _ => (signZ ((w i).2) : ℝ) * Real.log ((w i).1))]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun i _ => ?_
    by_cases h : ((w i).1 : ℕ) = p <;> simp [h]
  rw [h1]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [exponent, Int.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : ((w i).1 : ℕ) = p <;> simp [h]

lemma exponent_eq_zero_of_not_mem (s : Finset ℕ) {k : ℕ} (w : Word s k) {p : ℕ} (hp : p ∉ s) :
    exponent s w p = 0 := by
  rw [exponent]
  refine Finset.sum_eq_zero fun i _ => ?_
  simp only [show ¬ ((w i).1 : ℕ) = p from fun h => hp (h ▸ (w i).1.property), ite_false, zero_mul]

/-- A word's signed frequency vanishes exactly when its exponent vector does. Distinct prime
logarithms are independent over `ℚ`. -/
lemma wordFreq_eq_zero_iff (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) {k : ℕ} (w : Word s k) :
    wordFreq w = 0 ↔ exponent s w = 0 := by
  rw [wordFreq_eq s w]
  constructor
  · intro h
    funext p
    by_contra hne
    have hp : p ∈ s := by
      by_contra hp
      exact hne (exponent_eq_zero_of_not_mem s w hp)
    exact primeCombination_ne_zero' s hs (exponent s w) ⟨p, hp, hne⟩ h
  · intro h
    rw [h]
    simp

/-- **DEFINITION**. A clock assignment and a sign pattern, read as one word. -/
def wordEquiv {s : Finset ℕ} {k : ℕ} : (Fin k → ↥s) × (Fin k → Bool) ≃ Word s k where
  toFun q i := (q.1 i, q.2 i)
  invFun w := (fun i => (w i).1, fun i => (w i).2)
  left_inv q := Prod.ext rfl rfl
  right_inv _ := rfl

lemma character_word (s : Finset ℕ) {k : ℕ} (w : Word s k) (t : ℝ) :
    character s (exponent s w) t = Complex.exp (Complex.I * (wordFreq w * t)) := by
  rw [character_eq s (exponent s w) t, wordFreq_eq s w]

lemma exponent_eq_zero_iff_fourFreq (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (w : Word s 4) :
    exponent s w = 0 ↔
      TimeLineFourth.fourFreq (fun i => ((w i).1 : ℕ)) (fun i => (w i).2) = 0 := by
  rw [TimeLineFourth.fourFreq, ← wordFreq_eq_zero_iff s hs w]
  rfl

/-! ## The expansion into words -/

/-- A sum of averages of two terms, raised to the `k`-th power, expands over the words. -/
lemma sum_pow_word {k : ℕ} (s : Finset ℕ) (A B : ↥s → ℂ) :
    (∑ q : ↥s, (A q + B q) / 2) ^ k =
      ∑ w : Word s k,
        ((2 ^ k : ℕ) : ℂ)⁻¹ * ∏ i : Fin k, (if (w i).2 then A (w i).1 else B (w i).1) := by
  classical
  rw [Finset.sum_pow']
  have step (v : Fin k → ↥s) :
      (∏ i : Fin k, (A (v i) + B (v i)) / 2) =
        ∑ σ : Fin k → Bool, ((2 ^ k : ℕ) : ℂ)⁻¹ *
          ∏ i : Fin k, (if σ i then A (v i) else B (v i)) := by
    have hdiv (i : Fin k) :
        (A (v i) + B (v i)) / 2 = (A (v i) + B (v i)) * ((2 : ℂ)⁻¹) := by ring
    have hsplit (i : Fin k) :
        A (v i) + B (v i) = ∑ b : Bool, if b then A (v i) else B (v i) := by
      simp
    simp_rw [hdiv, Finset.prod_mul_distrib, hsplit]
    have hconst : (∏ _i : Fin k, ((2 : ℂ)⁻¹)) = ((2 ^ k : ℕ) : ℂ)⁻¹ := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      push_cast
      simp only [← one_div, one_div_pow]
    rw [hconst, Finset.prod_univ_sum, Fintype.piFinset_univ]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ => mul_comm _ _
  rw [Finset.sum_congr rfl fun v _ => step v,
    ← Finset.sum_product (Fintype.piFinset fun _i : Fin k => (Finset.univ : Finset ↥s))
      (Finset.univ : Finset (Fin k → Bool))
      (fun q : (Fin k → ↥s) × (Fin k → Bool) =>
        ((2 ^ k : ℕ) : ℂ)⁻¹ * ∏ i : Fin k, (if q.2 i then A (q.1 i) else B (q.1 i)))]
  refine Finset.sum_bij wordEquiv (fun _ _h => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro q₁ _ q₂ _ h
    exact wordEquiv.injective h
  · intro w _
    exact ⟨wordEquiv.symm w,
      Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun _ => Finset.mem_univ _, Finset.mem_univ _⟩,
      wordEquiv.apply_symm_apply w⟩

/-- One letter of a cosine as a power of `e^{ix}`. -/
lemma cos_term (b : Bool) (x : ℝ) :
    (if b then Complex.exp (Complex.I * x) else Complex.exp (-(Complex.I * x))) =
      Complex.exp (((signZ b : ℝ) : ℂ) * (Complex.I * ((x : ℝ) : ℂ))) := by
  cases b <;> simp [signZ]

/-- The reading raised to the `k`-th power, expanded over the words: each word is read as the
character of its exponent vector. -/
lemma reading_pow_exp (s : Finset ℕ) (k : ℕ) (t : ℝ) :
    ((∑ p ∈ s, Real.cos (t * Real.log p) : ℝ) : ℂ) ^ k =
      ∑ w : Word s k, ((2 ^ k : ℕ) : ℂ)⁻¹ * character s (exponent s w) t := by
  classical
  have hcast : ((∑ p ∈ s, Real.cos (t * Real.log p) : ℝ) : ℂ) =
      ∑ p ∈ s, (Real.cos (t * Real.log p) : ℂ) := Complex.ofReal_sum _ _
  have hsum : (∑ q : ↥s, (Real.cos (t * Real.log (q : ℕ)) : ℂ)) =
      ∑ p ∈ s, (Real.cos (t * Real.log p) : ℂ) := by
    rw [← Finset.sum_attach s (fun p => (Real.cos (t * Real.log p) : ℂ)), ← Finset.univ_eq_attach s]
  rw [hcast, ← hsum]
  simp_rw [TimeLineFourth.cos_as_exp]
  rw [sum_pow_word]
  refine Finset.sum_congr rfl fun w _ => ?_
  congr 1
  rw [character_word]
  simp_rw [cos_term, ← Complex.exp_sum]
  congr 1
  rw [wordFreq]
  push_cast
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  push_cast
  ring

/-! ## Balanced words -/

/-- **DEFINITION**. The balanced words: every clock is read as often with each sign. -/
def balancedWords (s : Finset ℕ) (k : ℕ) : Finset (Word s k) :=
  Finset.univ.filter fun w => exponent s w = 0

lemma sum_balanced_one {s : Finset ℕ} {k : ℕ} {M : Type*} [AddCommMonoidWithOne M] :
    (∑ w : Word s k, if exponent s w = 0 then (1 : M) else 0) =
      ((balancedWords s k).card : ℕ) • (1 : M) := by
  classical
  rw [← Finset.sum_filter, balancedWords, Finset.sum_const]

lemma signSum_eq_two_mul_card {k : ℕ} (σ : Fin k → Bool) :
    (∑ i : Fin k, signZ (σ i) : ℤ) =
      2 * ((Finset.univ.filter fun i => σ i = true).card : ℤ) - (k : ℤ) := by
  classical
  have h1 : (∑ i : Fin k, signZ (σ i)) =
      ((Finset.univ.filter fun i => σ i = true).card : ℤ) -
        ((Finset.univ.filter fun i => σ i = false).card : ℤ) := by
    rw [show (∑ i : Fin k, signZ (σ i)) =
      ∑ i : Fin k, (if σ i = true then (1 : ℤ) else -1) by
        refine Finset.sum_congr rfl fun i _ => ?_
        cases h : σ i <;> simp [signZ]]
    rw [Finset.sum_ite]
    simp only [Finset.sum_const, nsmul_eq_mul, Bool.not_eq_true]
    ring
  have h2 := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (p := fun i : Fin k => σ i = true)
  simp only [Bool.not_eq_true, Finset.card_univ, Fintype.card_fin] at h2
  rw [h1]
  linarith [h2]

/-- The exponent vector counts every sign of the word once. -/
lemma exponent_sum (s : Finset ℕ) {k : ℕ} (w : Word s k) :
    (∑ q ∈ s, exponent s w q) = ∑ i : Fin k, signZ ((w i).2) := by
  classical
  simp only [exponent, sum_group s (fun i => (w i).1.property) (fun i _ => signZ ((w i).2))]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun i _ => ?_
  by_cases h : ((w i).1 : ℕ) = p <;> simp [h]

/-- A balanced word has as many plus signs as minus signs, so its length is even. -/
lemma even_of_balanced {s : Finset ℕ} {k : ℕ} (w : Word s k) (h : exponent s w = 0) :
    k % 2 = 0 := by
  classical
  have h1 : (∑ q ∈ s, exponent s w q) = 0 := by simp [h]
  have h2 := exponent_sum s w
  rw [h1, signSum_eq_two_mul_card] at h2
  have h3 : (k : ℤ) = 2 * ((Finset.univ.filter fun i => (w i).2 = true).card : ℤ) := by linarith
  have h4 : k = 2 * (Finset.univ.filter fun i => (w i).2 = true).card := by exact_mod_cast h3
  rw [← Nat.even_iff]
  exact ⟨_, by linarith [h4]⟩

/-- An odd length has no balanced word. -/
lemma balancedWords_eq_empty_of_odd {s : Finset ℕ} {k : ℕ} (hk : k % 2 = 1) :
    balancedWords s k = ∅ := by
  classical
  rw [balancedWords, Finset.filter_eq_empty_iff]
  intro w _ h
  have := even_of_balanced w h
  omega

/-! ## The time side -/

lemma continuous_const_mul_character (s : Finset ℕ) {k : ℕ} (c : ℂ) (w : Word s k) :
    Continuous (fun t => c * character s (exponent s w) t) := by
  unfold character
  fun_prop

/-- A word's time average tends to its coefficient when the word is balanced and to `0` otherwise. -/
lemma tendsto_timeAvg_word (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) {k : ℕ} (c : ℂ) (w : Word s k) :
    Tendsto (fun T => timeAvg (fun t => c * character s (exponent s w) t) T) atTop
      (nhds (if exponent s w = 0 then c else 0)) := by
  have hmul : (fun T => timeAvg (fun t => c * character s (exponent s w) t) T) =
      fun T => c * timeAvg (character s (exponent s w)) T :=
    funext fun T => TimeLineFourth.timeAvg_const_mul _ _ _
  have hiff : (∑ p ∈ s, ((exponent s w p : ℤ) : ℝ) * Real.log p) = 0 ↔ exponent s w = 0 := by
    rw [← wordFreq_eq s w]
    exact wordFreq_eq_zero_iff s hs w
  have hchar : Tendsto (fun T => timeAvg (character s (exponent s w)) T) atTop
      (nhds (if exponent s w = 0 then (1 : ℂ) else 0)) := by
    have h := tendsto_timeAvg_character s (exponent s w)
    simp only [hiff] at h
    exact h
  rw [hmul]
  have hlim := (tendsto_const_nhds (x := c)).mul hchar
  by_cases h : exponent s w = 0
  · simp only [h, ite_true, mul_one] at hlim ⊢
    exact hlim
  · simp only [h, Bool.false_eq_true, ite_false, mul_zero] at hlim ⊢
    exact hlim

/-- On the time side each word contributes `1` exactly when it is balanced. -/
lemma tendsto_timeAvg_reading_pow_cplx (P : ℕ) (k : ℕ) :
    Tendsto (fun T => timeAvg (fun t => (primeReading P t : ℂ) ^ k) T) atTop
      (nhds ((((2 ^ k : ℕ) : ℝ)⁻¹ * ((balancedWords (primeClocks P) k).card : ℝ) : ℝ) : ℂ)) := by
  classical
  have hs : ∀ p ∈ primeClocks P, p.Prime := primeClocks_prime P
  have hfun : (fun t : ℝ => (primeReading P t : ℂ) ^ k) =
      fun t => ∑ w : Word (primeClocks P) k,
        ((2 ^ k : ℕ) : ℂ)⁻¹ * character (primeClocks P) (exponent (primeClocks P) w) t := by
    funext t
    exact reading_pow_exp _ k t
  rw [hfun]
  have hsum := tendsto_timeAvg_sum (Finset.univ : Finset (Word (primeClocks P) k))
    (fun w t => ((2 ^ k : ℕ) : ℂ)⁻¹ * character (primeClocks P) (exponent (primeClocks P) w) t)
    (fun w => if exponent (primeClocks P) w = 0 then ((2 ^ k : ℕ) : ℂ)⁻¹ else 0)
    (fun w _ => continuous_const_mul_character _ _ w)
    (fun w _ => tendsto_timeAvg_word (primeClocks P) hs _ w)
  have hlim : (∑ w : Word (primeClocks P) k,
      if exponent (primeClocks P) w = 0 then ((2 ^ k : ℕ) : ℂ)⁻¹ else 0) =
      ((((2 ^ k : ℕ) : ℝ)⁻¹ * ((balancedWords (primeClocks P) k).card : ℝ) : ℝ) : ℂ) := by
    have hpoint : ∀ w : Word (primeClocks P) k,
        (if exponent (primeClocks P) w = 0 then ((2 ^ k : ℕ) : ℂ)⁻¹ else 0) =
          ((2 ^ k : ℕ) : ℂ)⁻¹ * (if exponent (primeClocks P) w = 0 then (1 : ℂ) else 0) := by
      intro w
      by_cases h : exponent (primeClocks P) w = 0 <;> simp [h]
    rw [Finset.sum_congr rfl fun w _ => hpoint w, ← Finset.mul_sum, sum_balanced_one]
    push_cast
    ring
  rw [hlim] at hsum
  exact hsum

/-- Pass from a complex limit to the real reading with the same limit. -/
lemma tendsto_reading_real {P : ℕ} {k : ℕ} {L : ℝ}
    (h : Tendsto (fun T => timeAvg (fun t => (primeReading P t : ℂ) ^ k) T) atTop (nhds (L : ℂ))) :
    Tendsto (fun T => timeAvg (fun t => primeReading P t ^ k) T) atTop (nhds L) := by
  have hre := (Complex.continuous_re.tendsto (L : ℂ)).comp h
  simp only [Function.comp_def] at hre
  have hpoint : (fun T => (timeAvg (fun t => (primeReading P t : ℂ) ^ k) T).re) =
      fun T => timeAvg (fun t => primeReading P t ^ k) T := by
    funext T
    have hpow : timeAvg (fun t => (primeReading P t : ℂ) ^ k) T =
        timeAvg (fun t => ((primeReading P t ^ k : ℝ) : ℂ)) T := by
      apply congrArg (fun f => timeAvg f T)
      funext t
      exact (Complex.ofReal_pow (primeReading P t) k).symm
    rw [hpow, TimeLineFourth.timeAvg_ofReal, Complex.ofReal_re]
  simpa [hpoint, Complex.ofReal_re] using hre

/-! ## The torus of phases -/

/-- **DEFINITION**. The torus of phases: one circle `ℝ / 2πℤ` for each clock of `s`. -/
abbrev PhaseTorus (s : Finset ℕ) := ↥s → AddCircle (2 * Real.pi)

/-- **DEFINITION**. The product of the normalised Haar measures of the circles. -/
def torusMeasure (s : Finset ℕ) : Measure (PhaseTorus s) :=
  Measure.pi fun _ : ↥s => AddCircle.haarAddCircle

instance torusMeasure_isProbability (s : Finset ℕ) : IsProbabilityMeasure (torusMeasure s) := by
  rw [torusMeasure]
  exact Measure.pi.instIsProbabilityMeasure
    (μ := fun _ : ↥s => AddCircle.haarAddCircle (T := 2 * Real.pi))

instance torusMeasure_isAddLeftInvariant (s : Finset ℕ) :
    Measure.IsAddLeftInvariant (torusMeasure s) := by
  rw [torusMeasure]
  exact Measure.pi.isAddLeftInvariant
    (μ := fun _ : ↥s => AddCircle.haarAddCircle (T := 2 * Real.pi))

/-- **DEFINITION**. The cosine of a phase: the real part of the point of the unit circle it names. -/
def phaseCos (θ : AddCircle (2 * Real.pi)) : ℝ := ((AddCircle.toCircle θ : Circle) : ℂ).re

/-- Along the real line the phase cosine is the cosine. -/
lemma phaseCos_coe (x : ℝ) : phaseCos (((x : ℝ) : AddCircle (2 * Real.pi))) = Real.cos x := by
  unfold phaseCos
  rw [AddCircle.toCircle_apply_mk, Circle.coe_exp, Complex.exp_re]
  have h : (2 * Real.pi / (2 * Real.pi) * x) = x := by field_simp
  simp [Complex.mul_re, Complex.mul_im]

/-- The cosine of a phase is half the sum of the point and its inverse. -/
lemma phaseCos_eq (θ : AddCircle (2 * Real.pi)) :
    ((phaseCos θ : ℝ) : ℂ) =
      (((AddCircle.toCircle θ : Circle) : ℂ) + ((AddCircle.toCircle θ : Circle) : ℂ)⁻¹) / 2 := by
  have hinv : ((AddCircle.toCircle θ : Circle) : ℂ)⁻¹ =
      (starRingEnd ℂ) ((AddCircle.toCircle θ : Circle) : ℂ) :=
    Complex.inv_eq_conj (Circle.norm_coe _)
  rw [phaseCos, hinv, RCLike.add_conj]
  simp

/-- **DEFINITION**. The reading of the torus: the sum of the cosines of the phases. -/
def torusReading (s : Finset ℕ) (θ : PhaseTorus s) : ℝ := ∑ q : ↥s, phaseCos (θ q)

/-- **DEFINITION**. The time line inside the torus: at time `t` every clock sits at `t log p`. -/
def timePhase (s : Finset ℕ) (t : ℝ) : PhaseTorus s :=
  fun q => (((t * Real.log ((q : ℕ)) : ℝ)) : AddCircle (2 * Real.pi))

/-- The time line inside the torus carries the reading of the clocks. -/
lemma torusReading_timePhase (s : Finset ℕ) (t : ℝ) :
    torusReading s (timePhase s t) = ∑ p ∈ s, Real.cos (t * Real.log p) := by
  rw [torusReading, Finset.univ_eq_attach s,
    ← Finset.sum_attach s (fun p => Real.cos (t * Real.log p))]
  exact Finset.sum_congr rfl fun q _ => phaseCos_coe _

/-- The prime reading is the reading of the torus along the time line. -/
lemma primeReading_eq_torusReading (P : ℕ) (t : ℝ) :
    primeReading P t = torusReading (primeClocks P) (timePhase (primeClocks P) t) := by
  rw [primeReading]
  exact (torusReading_timePhase _ t).symm

/-- **DEFINITION**. The character of a word on the torus: each circle raised to the exponent of its
clock. -/
def torusChar (s : Finset ℕ) {k : ℕ} (w : Word s k) (θ : PhaseTorus s) : ℂ :=
  ∏ q : ↥s, ((AddCircle.toCircle (θ q) : Circle) : ℂ) ^ (exponent s w ((q : ℕ)) : ℤ)

lemma continuous_torusChar (s : Finset ℕ) {k : ℕ} (w : Word s k) : Continuous (torusChar s w) := by
  classical
  unfold torusChar
  apply continuous_finsetProd
  intro q _
  have h1 : Continuous (fun θ : PhaseTorus s => ((AddCircle.toCircle (θ q) : Circle) : ℂ)) :=
    continuous_subtype_val.comp
      ((AddCircle.continuous_toCircle (T := 2 * Real.pi)).comp (continuous_apply q))
  exact h1.zpow₀ (exponent s w ((q : ℕ)) : ℤ) (fun θ => Or.inr (Circle.coe_ne_zero _))

lemma prod_zpow_sum {ι : Type*} (u : Circle) (n : ι → ℤ) (t : Finset ι) :
    ∏ i ∈ t, u ^ n i = u ^ (∑ i ∈ t, n i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, ih, zpow_add]

/-- Signed letters on the circle, grouped by clock, form the character of the exponent vector. -/
lemma prod_word_char (s : Finset ℕ) {k : ℕ} (U : ↥s → Circle) (v : Fin k → ↥s) (σ : Fin k → Bool) :
    (∏ i : Fin k, (if σ i then U (v i) else (U (v i))⁻¹)) =
      ∏ q : ↥s, U q ^ ((exponent s (wordEquiv (v, σ)) ((q : ℕ))) : ℤ) := by
  classical
  have hsign (i : Fin k) : (if σ i then U (v i) else (U (v i))⁻¹) = U (v i) ^ (signZ (σ i)) := by
    cases h : σ i <;> simp [h, signZ]
  simp_rw [hsign]
  rw [prod_group (Finset.univ : Finset (↥s)) (fun i => (Finset.mem_univ (v i)))
    (fun i _ => U (v i) ^ (signZ (σ i)))]
  refine Finset.prod_congr rfl fun q _ => ?_
  rw [← Finset.prod_filter]
  have hconst : (∏ i ∈ Finset.univ.filter (fun i => v i = q), U (v i) ^ (signZ (σ i))) =
      ∏ i ∈ Finset.univ.filter (fun i => v i = q), U q ^ (signZ (σ i)) :=
    Finset.prod_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
  rw [hconst, prod_zpow_sum, Finset.sum_filter]
  rfl

/-- The reading of the torus raised to the `k`-th power, expanded over the words. -/
lemma torusReading_pow_exp (s : Finset ℕ) (k : ℕ) (θ : PhaseTorus s) :
    ((torusReading s θ : ℝ) : ℂ) ^ k =
      ∑ w : Word s k, ((2 ^ k : ℕ) : ℂ)⁻¹ * torusChar s w θ := by
  have h : ((torusReading s θ : ℝ) : ℂ) =
      ∑ q : ↥s, (((AddCircle.toCircle (θ q) : Circle) : ℂ) +
        ((AddCircle.toCircle (θ q) : Circle) : ℂ)⁻¹) / 2 := by
    rw [torusReading, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun q _ => phaseCos_eq _
  rw [h, sum_pow_word]
  refine Finset.sum_congr rfl fun w _ => ?_
  congr 1
  exact prod_word_char s (fun q => AddCircle.toCircle (θ q)) (fun i => (w i).1) (fun i => (w i).2)

/-- `e^{iπ}` is not `1`: `π` is not an integer multiple of `2π`. -/
lemma exp_pi_ne_one : Circle.exp (Real.pi : ℝ) ≠ 1 := by
  intro h
  obtain ⟨n, hn⟩ := Circle.exp_eq_one.mp h
  by_cases hn1 : 1 ≤ n
  · have h2 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    push_cast at hn
    nlinarith [Real.pi_pos]
  · push Not at hn1
    have hle : n ≤ 0 := by omega
    have h2 : (n : ℝ) ≤ 0 := by exact_mod_cast hle
    push_cast at hn
    nlinarith [Real.pi_pos]

/-- The phase `π / m` is not a `m`-th root of unity for `m ≠ 0`: its `m`-th power is `e^{iπ}`. -/
lemma toCircle_pow_nat_ne_one {m : ℕ} (hm : m ≠ 0) :
    AddCircle.toCircle (((Real.pi / ((m : ℕ) : ℝ)) : ℝ) : AddCircle (2 * Real.pi)) ^ m ≠ 1 := by
  intro h
  rw [← AddCircle.toCircle_nsmul, ← AddCircle.coe_nsmul, nsmul_eq_mul,
    show ((m : ℝ) * (Real.pi / (m : ℝ)) : ℝ) = (Real.pi : ℝ) from by field_simp,
    AddCircle.toCircle_apply_mk,
    show (2 * Real.pi / (2 * Real.pi) * Real.pi) = Real.pi from by field_simp] at h
  exact exp_pi_ne_one h

/-- The phase `π / n` has `n`-th power different from `1` for every `n ≠ 0`. -/
lemma toCircle_pow_ne_one {n : ℤ} (hn : n ≠ 0) :
    ((AddCircle.toCircle (((Real.pi / (n : ℝ)) : ℝ) : AddCircle (2 * Real.pi)) : Circle) : ℂ) ^ n ≠ 1 := by
  intro h
  have h' : ((AddCircle.toCircle (((Real.pi / (n : ℝ)) : ℝ) : AddCircle (2 * Real.pi)) ^ n : Circle) : ℂ) =
      (1 : ℂ) := h
  have hC : AddCircle.toCircle (((Real.pi / (n : ℝ)) : ℝ) : AddCircle (2 * Real.pi)) ^ n = 1 :=
    Circle.coe_eq_one.mp h'
  rcases n with m | m
  · rw [Int.ofNat_eq_natCast, Int.cast_natCast, zpow_ofNat] at hC
    exact toCircle_pow_nat_ne_one (by omega) hC
  · have hneg : (((Real.pi / (Int.negSucc m : ℤ) : ℝ)) : ℝ) =
        -(Real.pi / ((m + 1 : ℕ) : ℝ)) := by
      push_cast
      ring
    have hstep : AddCircle.toCircle (((Real.pi / ((m + 1 : ℕ) : ℝ)) : ℝ) : AddCircle (2 * Real.pi)) ^ (m + 1) = 1 := by
      simp only [Int.cast_negSucc, zpow_negSucc, hneg, AddCircle.toCircle_neg, inv_pow,
        inv_eq_one] at hC
      simpa using hC
    exact toCircle_pow_nat_ne_one (by omega) hstep

/-- A character of the torus averages to `1` when its exponent vector vanishes and to `0`
otherwise: translating the torus multiplies the average by a factor different from `1`. -/
theorem integral_torusChar (s : Finset ℕ) {k : ℕ} (w : Word s k) :
    (∫ θ, torusChar s w θ ∂torusMeasure s) = if exponent s w = 0 then 1 else 0 := by
  classical
  by_cases hzero : exponent s w = 0
  · have h1 : torusChar s w = fun _ => 1 := by
      funext θ
      unfold torusChar
      simp [hzero]
    rw [h1]
    simp [hzero]
  · obtain ⟨q₀, hq₀⟩ : ∃ q : ℕ, exponent s w q ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hzero (funext hall)
    have hq₀mem : q₀ ∈ s := by
      by_contra h
      exact hq₀ (exponent_eq_zero_of_not_mem s w h)
    have hcont := continuous_torusChar s w
    set a : PhaseTorus s := fun q => if ((q : ℕ)) = q₀ then
        (((Real.pi / (exponent s w q₀ : ℝ)) : ℝ) : AddCircle (2 * Real.pi)) else 0 with ha
    have hshift : (∫ θ, torusChar s w (a + θ) ∂torusMeasure s) =
        ∫ θ, torusChar s w θ ∂torusMeasure s := by
      have hmp := measurePreserving_add_left (torusMeasure s) a
      calc (∫ θ, torusChar s w (a + θ) ∂torusMeasure s) =
          ∫ y, torusChar s w y ∂Measure.map (fun x => a + x) (torusMeasure s) :=
            (MeasureTheory.integral_map hmp.measurable.aemeasurable hcont.aestronglyMeasurable).symm
        _ = ∫ θ, torusChar s w θ ∂torusMeasure s := by rw [hmp.map_eq]
    have hmul (θ : PhaseTorus s) :
        torusChar s w (a + θ) = torusChar s w a * torusChar s w θ := by
      unfold torusChar
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun q _ => ?_
      simp only [Pi.add_apply, AddCircle.toCircle_add, Circle.coe_mul, mul_zpow]
    have hA : torusChar s w a ≠ 1 := by
      have hval : torusChar s w a =
          ((AddCircle.toCircle (((Real.pi / (exponent s w q₀ : ℝ)) : ℝ) : AddCircle (2 * Real.pi)) : Circle) : ℂ) ^
            (exponent s w q₀ : ℤ) := by
        unfold torusChar
        rw [Finset.prod_eq_single_of_mem (⟨q₀, hq₀mem⟩ : ↥s) (Finset.mem_univ _)]
        · simp only [ha]
          simp
        · intro b _ hb
          have hne : ((b : ℕ)) ≠ q₀ := fun h => hb (Subtype.ext h)
          simp only [ha]
          simp [hne]
      rw [hval]
      exact toCircle_pow_ne_one hq₀
    have hI : (∫ θ, torusChar s w θ ∂torusMeasure s) =
        torusChar s w a * ∫ θ, torusChar s w θ ∂torusMeasure s := by
      calc (∫ θ, torusChar s w θ ∂torusMeasure s) =
          ∫ θ, torusChar s w (a + θ) ∂torusMeasure s := hshift.symm
        _ = ∫ θ, torusChar s w a * torusChar s w θ ∂torusMeasure s :=
          MeasureTheory.integral_congr_ae (Eventually.of_forall hmul)
        _ = torusChar s w a * ∫ θ, torusChar s w θ ∂torusMeasure s :=
          MeasureTheory.integral_const_mul _ _
    have hzeroI : (∫ θ, torusChar s w θ ∂torusMeasure s) = 0 := by
    have hstep : (torusChar s w a - 1) * (∫ θ, torusChar s w θ ∂torusMeasure s) = 0 := by
      linear_combination hI
    rcases mul_eq_zero.mp hstep with h | h
      · exact absurd (sub_eq_zero.mp h) hA
      · exact h
    rw [hzeroI]
    simp [hzero]

/-- **DEFINITION**. The `k`-th moment of independent uniform phases: the average of the `k`-th
power of the reading over the torus. -/
def torusMoment (s : Finset ℕ) (k : ℕ) : ℝ := ∫ θ, torusReading s θ ^ k ∂torusMeasure s

lemma integrable_const_mul_torusChar (s : Finset ℕ) {k : ℕ} (c : ℂ) (w : Word s k) :
    MeasureTheory.Integrable (fun θ => c * torusChar s w θ) (torusMeasure s) :=
  MeasureTheory.integrableOn_univ.mp
    (((continuous_const.mul (continuous_torusChar s w)).locallyIntegrable.integrableOn_isCompact
      isCompact_univ).mono_set (measure_ne_top (torusMeasure s) Set.univ)
      (Set.subset_univ Set.univ))

/-- On the torus side each word contributes `1` exactly when it is balanced. -/
lemma torusMoment_eq (s : Finset ℕ) (k : ℕ) :
    torusMoment s k = ((2 ^ k : ℕ) : ℝ)⁻¹ * ((balancedWords s k).card : ℝ) := by
  classical
  have hint (w : Word s k) : MeasureTheory.Integrable
      (fun θ => ((2 ^ k : ℕ) : ℂ)⁻¹ * torusChar s w θ) (torusMeasure s) :=
    integrable_const_mul_torusChar s _ w
  have key : ((torusMoment s k : ℝ) : ℂ) =
      ∑ w : Word s k, ((2 ^ k : ℕ) : ℂ)⁻¹ * (if exponent s w = 0 then (1 : ℂ) else 0) := by
    rw [torusMoment]
    rw [show (((∫ θ, torusReading s θ ^ k ∂torusMeasure s : ℝ) : ℂ)) =
        ∫ θ, ((torusReading s θ ^ k : ℝ) : ℂ) ∂torusMeasure s from
      _root_.integral_ofReal (𝕜 := ℂ).symm]
    simp_rw [Complex.ofReal_pow, torusReading_pow_exp]
    rw [MeasureTheory.integral_finsetSum _ hint]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [integral_torusChar s w]
  have hcast : ((((2 ^ k : ℕ) : ℝ)⁻¹ * ((balancedWords s k).card : ℝ) : ℝ) : ℂ) =
      ∑ w : Word s k, ((2 ^ k : ℕ) : ℂ)⁻¹ * (if exponent s w = 0 then (1 : ℂ) else 0) := by
    rw [← Finset.mul_sum, sum_balanced_one]
    push_cast
    ring
  apply Complex.ofReal_injective
  exact key.trans hcast.symm

/-! ## The theorems -/

/-- **THEOREM**. For every `P` and every `k` the time average of `S_P(t) ^ k` converges, and its
limit is the average of `(∑_{p ≤ P} cos θ_p) ^ k` over the torus `θ_p ∈ ℝ / 2πℤ`, with the
product of the normalised Haar measures. -/
theorem tendsto_timeAvg_reading_pow (P : ℕ) (k : ℕ) :
    Tendsto (fun T => timeAvg (fun t => primeReading P t ^ k) T) atTop
      (nhds (torusMoment (primeClocks P) k)) := by
  have h := tendsto_timeAvg_reading_pow_cplx P k
  rw [← torusMoment_eq] at h
  exact tendsto_reading_real h

/-- **THEOREM**. The common value is `2⁻ᵏ` times the number of balanced words. -/
theorem moment_eq_count (P : ℕ) (k : ℕ) :
    limUnder atTop (fun T => timeAvg (fun t => primeReading P t ^ k) T) =
      ((2 ^ k : ℕ) : ℝ)⁻¹ * ((balancedWords (primeClocks P) k).card : ℝ) := by
  rw [(tendsto_timeAvg_reading_pow P k).limUnder_eq]
  exact torusMoment_eq _ k

/-- **THEOREM**. For odd `k` no word is balanced and the moment of the phases is `0`. -/
theorem odd_moments_vanish (P : ℕ) {k : ℕ} (hk : k % 2 = 1) :
    torusMoment (primeClocks P) k = 0 := by
  rw [torusMoment_eq, balancedWords_eq_empty_of_odd hk]
  simp

/-- **THEOREM**. For odd `k` the time average of `S_P(t) ^ k` tends to `0`. -/
theorem tendsto_timeAvg_reading_pow_of_odd (P : ℕ) {k : ℕ} (hk : k % 2 = 1) :
    Tendsto (fun T => timeAvg (fun t => primeReading P t ^ k) T) atTop (nhds 0) := by
  rw [← odd_moments_vanish P hk]
  exact tendsto_timeAvg_reading_pow P k

/-- **THEOREM**. The headline restatement. For every `k`, the long-time moments of one time line
read through the prime clocks equal the moments of independent uniform phases. -/
theorem moments_agree_with_independent (P : ℕ) (k : ℕ) :
    limUnder atTop (fun T => timeAvg (fun t => primeReading P t ^ k) T) =
      torusMoment (primeClocks P) k :=
  (tendsto_timeAvg_reading_pow P k).limUnder_eq

/-! ## Agreement with the second and fourth moments -/

/-- **DEFINITION**. The two-letter word over a clock: once with the sign and once against it. -/
def twoWord {s : Finset ℕ} (q : ↥s) (b : Bool) : Word s 2 :=
  fun i => if i = 0 then (q, b) else (q, !b)

lemma twoWord_zero {s : Finset ℕ} (q : ↥s) (b : Bool) : twoWord (s := s) q b 0 = (q, b) := by
  simp [twoWord]

lemma twoWord_one {s : Finset ℕ} (q : ↥s) (b : Bool) : twoWord (s := s) q b 1 = (q, !b) := by
  simp [twoWord]

/-- A two-letter word on one clock, with opposite signs, is balanced. -/
lemma exponent_twoWord {s : Finset ℕ} (q : ↥s) (b : Bool) : exponent s (twoWord q b) = 0 := by
  funext p
  simp only [exponent, Fin.sum_univ_two, twoWord_zero, twoWord_one]
  rcases eq_or_ne ((q : ℕ)) p with h | h
  · simp only [h, ite_true, signZ]
    cases b <;> simp
  · simp [h, signZ]

/-- A balanced two-letter word reads one clock with opposite signs. -/
lemma word_eq_twoWord {s : Finset ℕ} {w : Word s 2} (h : exponent s w = 0) :
    w = twoWord (w 0).1 (w 0).2 := by
  have h' := congrFun h (((w 0).1 : ℕ))
  simp only [exponent, Fin.sum_univ_two, Pi.zero_apply, eq_self_iff_true, ite_true] at h'
  rcases eq_or_ne ((w 1).1 : ℕ) ((w 0).1 : ℕ) with heq | hne
  · simp only [heq, eq_self_iff_true, ite_true] at h'
    have heq' : (w 1).1 = (w 0).1 := Subtype.ext heq
    have hb : (w 1).2 = !((w 0).2) := by
      cases hw0 : (w 0).2 <;> cases hw1 : (w 1).2 <;> simp_all [signZ]
    funext i
    fin_cases i
    · simp [twoWord]
    · show w 1 = twoWord (w 0).1 (w 0).2 1
      rw [twoWord_one]
      exact Prod.ext heq' hb
  · simp only [hne, Bool.false_eq_true, ite_false, add_zero] at h'
    cases hw0 : (w 0).2 <;> simp [signZ, hw0] at h'

/-- Two balanced two-letter words for each clock. -/
lemma card_balancedWords_two (s : Finset ℕ) : (balancedWords s 2).card = 2 * s.card := by
  classical
  have h : (balancedWords s 2).card = (Finset.univ : Finset (↥s × Bool)).card := by
    refine Finset.card_bij (fun w _ => w 0) (fun _ _ => Finset.mem_univ _) ?_ ?_
    · intro w₁ h₁ w₂ h₂ heq
      rw [word_eq_twoWord ((Finset.mem_filter.mp h₁).2),
        word_eq_twoWord ((Finset.mem_filter.mp h₂).2)]
      exact congrArg₂ twoWord (congrArg Prod.fst heq) (congrArg Prod.snd heq)
    · intro b _
      exact ⟨twoWord b.1 b.2,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, exponent_twoWord b.1 b.2⟩,
        twoWord_zero _ _⟩
  rw [Finset.card_univ, Fintype.card_prod, Fintype.card_coe, Fintype.card_bool] at h
  omega

/-- The balanced four-letter words are the resonant quadruples of `TimeLineFourth`: six balanced
sign patterns with `2 · (card s)² − card s` matches each. -/
lemma card_balancedWords_four (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    ((balancedWords s 4).card : ℝ) = 6 * (2 * (s.card : ℝ) ^ 2 - s.card) := by
  classical
  have h1 : ((balancedWords s 4).card : ℝ) =
      ∑ q ∈ (Fintype.piFinset (fun _ : Fin 4 => s) ×ˢ (Finset.univ : Finset (Fin 4 → Bool))).filter
        (fun q => TimeLineFourth.fourFreq q.1 q.2 = 0), (1 : ℝ) := by
    simp only [balancedWords, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
    refine Finset.sum_bij (fun w _ => ((fun i : Fin 4 => ((w i).1 : ℕ)), fun i => (w i).2))
      (fun w hw => Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Fintype.mem_piFinset.mpr fun i => (w i).1.property, Finset.mem_univ _⟩, ?_⟩) ?_ ?_
        (fun _ _ => rfl)
    · exact (exponent_eq_zero_iff_fourFreq s hs w).mp (Finset.mem_filter.mp hw).2
    · intro w₁ _ w₂ _ h
      obtain ⟨h1, h2⟩ := Prod.mk.inj_iff.mp h
      funext i
      exact Prod.ext (Subtype.ext (congrFun h1 i)) (congrFun h2 i)
    · intro q hq
      obtain ⟨v, σ⟩ := q
      have hq' := Finset.mem_filter.mp hq
      have hv : ∀ i, v i ∈ s := fun i => (Fintype.mem_piFinset.mp hq'.1) i
      refine ⟨wordEquiv (fun i => ⟨v i, hv i⟩, σ),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      exact (exponent_eq_zero_iff_fourFreq s hs _).mpr hq'.2
  rw [h1, Finset.sum_filter, Finset.sum_product]
  refine Eq.trans (Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun σ _ => rfl) ?_
  exact TimeLineFourth.zeroFreq_total s hs

/-- **THEOREM**. For `k = 2` the moment is `π(P) / 2`: the limit of `TimeLineHull`. -/
theorem second_moment_eq_hull (P : ℕ) :
    torusMoment (primeClocks P) 2 = (Nat.primeCounting P : ℝ) / 2 := by
  rw [torusMoment_eq, card_balancedWords_two, primeClocks_card]
  have h4 : ((2 ^ 2 : ℕ) : ℝ) = 4 := by norm_num
  rw [h4]
  push_cast
  ring

/-- **THEOREM**. For `k = 4` the moment is `3 · (π(P) / 2)² − (3 / 8) · π(P)`: the limit of
`TimeLineFourth`. -/
theorem fourth_moment_eq_fourth (P : ℕ) :
    torusMoment (primeClocks P) 4 =
      3 * ((Nat.primeCounting P : ℝ) / 2) ^ 2 - (3 / 8) * (Nat.primeCounting P : ℝ) := by
  rw [torusMoment_eq, card_balancedWords_four _ (primeClocks_prime P), primeClocks_card]
  have h16 : ((2 ^ 4 : ℕ) : ℝ) = 16 := by norm_num
  rw [h16, ← TimeLineFourth.moment_algebra ((Nat.primeCounting P : ℝ))]
  ring

/-- **THEOREM**. The second moment: the time line, the torus and `TimeLineHull` agree. -/
theorem second_moment_limit (P : ℕ) :
    limUnder atTop (fun T => timeAvg (fun t => primeReading P t ^ 2) T) =
      (Nat.primeCounting P : ℝ) / 2 := by
  rw [moments_agree_with_independent]
  exact second_moment_eq_hull P

/-- **THEOREM**. The fourth moment: the time line, the torus and `TimeLineFourth` agree. -/
theorem fourth_moment_limit (P : ℕ) :
    limUnder atTop (fun T => timeAvg (fun t => primeReading P t ^ 4) T) =
      3 * ((Nat.primeCounting P : ℝ) / 2) ^ 2 - (3 / 8) * (Nat.primeCounting P : ℝ) := by
  rw [moments_agree_with_independent]
  exact fourth_moment_eq_fourth P

#print axioms integral_torusChar
#print axioms tendsto_timeAvg_reading_pow
#print axioms moment_eq_count
#print axioms odd_moments_vanish
#print axioms tendsto_timeAvg_reading_pow_of_odd
#print axioms moments_agree_with_independent
#print axioms second_moment_eq_hull
#print axioms fourth_moment_eq_fourth
#print axioms second_moment_limit
#print axioms fourth_moment_limit

end

end Unification.TimeLineMoments
