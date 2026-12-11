import Unification.NestedTorus
import Unification.PrimePeriodClocks
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.FinCases

/-!
# A line through the prime clocks

The time line has one parameter. Read it through every prime clock at once:
`t ↦ (t · log p)` on the circle, for each prime `p`. The logarithms of the primes are
independent over `ℚ`, so the line never closes and passes arbitrarily near every point of
the torus with one circle per prime. A one-dimensional line therefore carries an
infinite-dimensional torus as its closure.

A single reading that combines many prime clocks, such as `∑ p, cos (t log p)`, sees
mutually independent phases. Its values along the line therefore concentrate like a sum of
independent random terms. A one-dimensional time ordering carries an infinite-dimensional
object, and readings of it concentrate.

**BRIDGE** (Kronecker–Weyl). The flow `t ↦ (t log p)_p` is equidistributed in the prime torus.

**BRIDGE** (Bohr–Jessen). The distribution of a partial Euler product along the line has a density.

**BRIDGE** (Selberg). `log |ζ(1/2 + it)|` is Gaussian with variance `(1/2) log log T`.

**THESIS**. Time is a one-dimensional ordering whose closure is an infinite-dimensional object,
and what a record sees of it is a concentrated value.

## REPORT

**THEOREM**. For real `w ≠ 0` the time average of `exp (i w t)`, and of `cos (w t)`, tends to `0`.
The time average of the constant function `1` is `1`.

**THEOREM**. A nonzero integer combination of logarithms of distinct primes is nonzero, by
`NestedTorus.primeLog_independent`. The time average of `∏_p exp (i k_p t log p)` tends to `0`
unless every coefficient vanishes, and to `1` for the zero combination.

**THEOREM**. For `S_P(t) = ∑_{p ≤ P} cos (t log p)`, the time average of `S_P(t)²` tends to
`π(P) / 2`, the variance of `π(P)` independent uniform-phase cosines.

**THEOREM**. A signed sum of four prime logarithms vanishes if and only if every prime's
signs cancel. The sum is nonzero whenever the number of plus signs is not two. For the
sign pattern `+ + − −`, the sum vanishes if and only if the two positive primes are the two
negative primes, in either order.

The time average of `S_P(t)⁴` is expected to tend to `3 · (π(P) / 2)² − (3/8) · π(P)`,
the fourth moment of `π(P)` independent uniform-phase cosines. That limit is not proved
here. What remains is to expand the fourth power, pass the time average through the finite
sum, and add the pairing counts: six choices of two plus signs, and `2π(P)² − π(P)` matching
quadruples for each of them. Dividing by `16` gives the constant above.

**THEOREM**. For every `c > 0` and every `δ > 0`, the fraction of `t ∈ (0, T]` on which
`|S_P(t)| > c √π(P)` is at most `1/(2c²) + δ` for all large `T`. Chebyshev and the second
moment give the limsup bound `1/(2c²)`. The second moment's convergence has no rate, so the
eventual bound keeps an arbitrary positive margin.

Equidistribution, the Bohr–Jessen density and Selberg's central limit theorem are **BRIDGE**.
The reading of time is **THESIS**.
-/

namespace Unification.TimeLineHull

open scoped BigOperators
open MeasureTheory intervalIntegral Filter

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **DEFINITION**. The mean of a reading `f` over the time interval from `0` to `T`. -/
def timeAvg (f : ℝ → E) (T : ℝ) : E := T⁻¹ • ∫ t in (0:ℝ)..T, f t

theorem timeAvg_const [CompleteSpace E] {T : ℝ} (hT : 0 < T) (c : E) :
    timeAvg (fun _ => c) T = c := by
  have h2 : volume.real (Set.Ioc T (0:ℝ)) = 0 := by
    rw [measureReal_def, Real.volume_Ioc, ENNReal.ofReal_eq_zero.mpr (sub_nonpos.mpr hT.le),
      ENNReal.toReal_zero]
  rw [timeAvg, intervalIntegral.integral_const', measureReal_def, Real.volume_Ioc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hT.le), sub_zero, h2, sub_zero, inv_smul_smul₀ hT.ne']

theorem timeAvg_add (f g : ℝ → E) (T : ℝ)
    (hf : IntervalIntegrable f volume (0:ℝ) T) (hg : IntervalIntegrable g volume (0:ℝ) T) :
    timeAvg (f + g) T = timeAvg f T + timeAvg g T := by
  simp only [timeAvg, Pi.add_apply]
  rw [intervalIntegral.integral_add hf hg, smul_add]

theorem timeAvg_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → E) (T : ℝ)
    (h : ∀ i ∈ s, IntervalIntegrable (f i) volume (0:ℝ) T) :
    timeAvg (fun t => ∑ i ∈ s, f i t) T = ∑ i ∈ s, timeAvg (f i) T := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [timeAvg]
  | insert a s ha ih =>
    classical
    simp only [Finset.sum_insert ha]
    show timeAvg (f a + fun t => ∑ i ∈ s, f i t) T = _
    rw [timeAvg_add (f a) (fun t => ∑ i ∈ s, f i t) T (h a (Finset.mem_insert_self a s))
        (⟨MeasureTheory.integrable_finsetSum (μ := volume.restrict (Set.Ioc (0:ℝ) T)) s
          (f := fun i => f i) fun i hi => (h i (Finset.mem_insert_of_mem hi)).1,
          MeasureTheory.integrable_finsetSum s
            (f := fun i => f i) fun i hi => (h i (Finset.mem_insert_of_mem hi)).2⟩),
      ih fun i hi => h i (Finset.mem_insert_of_mem hi)]

theorem tendsto_timeAvg_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → E) (a : ι → E)
    (hc : ∀ i ∈ s, Continuous (f i))
    (h : ∀ i ∈ s, Tendsto (fun T => timeAvg (f i) T) atTop (nhds (a i))) :
    Tendsto (fun T => timeAvg (fun t => ∑ i ∈ s, f i t) T) atTop (nhds (∑ i ∈ s, a i)) := by
  have e : (fun T => timeAvg (fun t => ∑ i ∈ s, f i t) T) =
      fun T => ∑ i ∈ s, timeAvg (f i) T := by
    funext T
    exact timeAvg_sum s f T fun i hi => (hc i hi).intervalIntegrable 0 T
  rw [e]
  exact tendsto_finsetSum s h

/-- A reading whose mean is eventually bounded by a constant times `T⁻¹` has mean tending
to zero. -/
theorem tendsto_timeAvg_zero_of_bound {f : ℝ → E} {C : ℝ}
    (h : ∀ᶠ T in atTop, ‖timeAvg f T‖ ≤ C * T⁻¹) :
    Tendsto (fun T => timeAvg f T) atTop (nhds 0) := by
  have hB : Tendsto (fun T => C * T⁻¹) atTop (nhds (0:ℝ)) := by
    simpa using (tendsto_const_nhds (x := C)).mul tendsto_inv_atTop_zero
  have hle : ∀ᶠ T in atTop, C * T⁻¹ =
      (fun T => if ‖timeAvg f T‖ ≤ C * T⁻¹ then C * T⁻¹ else ‖timeAvg f T‖) T :=
    h.mono fun _ hT => by simp [hT]
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hB.congr' hle)
    (fun _ => norm_nonneg _) (fun T => by
      by_cases hT : ‖timeAvg f T‖ ≤ C * T⁻¹ <;> simp [hT])

/-- **THEOREM** (1). The time average of `exp (i w t)` is `1` for the constant `w = 0` and
tends to `0` for every other real frequency. -/
theorem tendsto_timeAvg_exp (w : ℝ) :
    Tendsto (fun T => timeAvg (fun t => Complex.exp (Complex.I * (w * t))) T) atTop
      (nhds (if w = 0 then 1 else 0)) := by
  by_cases hw : w = 0
  · have h1 : (fun t : ℝ => Complex.exp (Complex.I * (w * t))) = fun _ => (1:ℂ) := by
      funext t; simp [hw]
    have heq : (fun T => timeAvg (fun t : ℝ => Complex.exp (Complex.I * (w * t))) T) =ᶠ[atTop]
        fun _ => (1:ℂ) := by
      filter_upwards [eventually_atTop.2 ⟨(1:ℝ), fun T hT => hT⟩] with T hT
      rw [h1, timeAvg_const (lt_of_lt_of_le zero_lt_one hT)]
    rw [tendsto_congr' heq]
    simp [hw]
  simp only [hw, ite_false]
  have he : (fun t : ℝ => Complex.exp (Complex.I * (w * t))) =
      fun t : ℝ => Complex.exp (Complex.I * w * t) := by
    funext t; ring_nf
  have havg : ∀ T ≠ 0, timeAvg (fun t : ℝ => Complex.exp (Complex.I * (w * t))) T =
      T⁻¹ • ((Complex.exp (Complex.I * w * T) - 1) / (Complex.I * w)) := by
    intro T hT
    have hwI : Complex.I * w ≠ 0 := by
      intro h
      have h2 : (w : ℂ).re = 0 := by simpa using congrArg Complex.im h
      exact hw (by exact_mod_cast h2)
    simp only [timeAvg, he, integral_exp_mul_complex hwI]
    simp
  have hnorm : ∀ T : ℝ, ‖Complex.exp (Complex.I * w * T)‖ = 1 := by
    intro T
    rw [Complex.norm_exp]
    have hre : (Complex.I * w * T).re = 0 := by
      simp [Complex.mul_re]
    rw [hre, Real.exp_zero]
  refine tendsto_timeAvg_zero_of_bound (C := (2:ℝ) / |w|) ?_
  filter_upwards [eventually_atTop.2 ⟨(1:ℝ), fun T hT => hT⟩] with T hT
  have hT0 : 0 < T := lt_of_lt_of_le zero_lt_one hT
  rw [havg T hT0.ne']
  have hwabs : ‖(w : ℂ)‖ = |w| := by simp
  simp only [norm_smul, norm_div, Complex.norm_mul, Complex.norm_I, one_mul, hwabs,
    Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hT0)]
  calc
    T⁻¹ * (‖Complex.exp (Complex.I * w * T) - 1‖ / |w|) ≤
        T⁻¹ * ((‖Complex.exp (Complex.I * w * T)‖ + ‖(1:ℂ)‖) / |w|) := by
      gcongr
      exact norm_sub_le _ _
    _ = (2 / |w|) * T⁻¹ := by rw [hnorm T, show ‖(1:ℂ)‖ = 1 by simp]; ring

/-- **THEOREM** (1, real form). The time average of `cos (w t)`. -/
theorem tendsto_timeAvg_cos (w : ℝ) :
    Tendsto (fun T => timeAvg (fun t => Real.cos (t * w)) T) atTop
      (nhds (if w = 0 then 1 else 0)) := by
  by_cases hw : w = 0
  · have h1 : (fun t : ℝ => Real.cos (t * w)) = fun _ => (1:ℝ) := by
      funext t; simp [hw]
    have heq : (fun T => timeAvg (fun t : ℝ => Real.cos (t * w)) T) =ᶠ[atTop] fun _ => (1:ℝ) := by
      filter_upwards [eventually_atTop.2 ⟨(1:ℝ), fun T hT => hT⟩] with T hT
      rw [h1, timeAvg_const (lt_of_lt_of_le zero_lt_one hT)]
    rw [tendsto_congr' heq]
    simp [hw]
  simp only [hw, ite_false]
  have hcont : Continuous (fun y : ℝ => Real.sin (w * y) / w) := by continuity
  have hint : ∀ T : ℝ, ∫ t in (0:ℝ)..T, Real.cos (t * w) = Real.sin (w * T) / w := by
    intro T
    have hd : ∀ x ∈ Set.uIcc (0:ℝ) T, HasDerivAt (fun y : ℝ => Real.sin (w * y) / w) (Real.cos (x * w)) x := by
      intro x _
      have h2 := ((Real.hasDerivAt_sin (w * x)).comp x
        ((hasDerivAt_id x).const_mul w)).mul_const w⁻¹
      convert h2 using 1 <;> simp [div_eq_mul_inv, hw] <;> ring_nf
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((Real.continuous_cos.comp (continuous_id.mul continuous_const)).intervalIntegrable 0 T)]
    simp
  have havg0 : ∀ T ≠ 0, timeAvg (fun t => Real.cos (t * w)) T =
      T⁻¹ • (Real.sin (w * T) / w) := by
    intro T hT
    simp only [timeAvg, hint T]
  refine tendsto_timeAvg_zero_of_bound (C := (1:ℝ) / |w|) ?_
  filter_upwards [eventually_atTop.2 ⟨(1:ℝ), fun T hT => hT⟩] with T hT
  have hT0 : 0 < T := lt_of_lt_of_le zero_lt_one hT
  rw [havg0 T hT0.ne']
  simp only [norm_smul, norm_div, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hT0)]
  have h2 : |Real.sin (w * T)| ≤ 1 := abs_le.mpr ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩
  calc
    T⁻¹ * (|Real.sin (w * T)| / |w|) ≤ T⁻¹ * ((1:ℝ) / |w|) := by gcongr
    _ = ((1:ℝ) / |w|) * T⁻¹ := by ring

/-- **THEOREM** (2). Distinct prime logarithms never resonate. A nonzero integer combination
of the logarithms of finitely many distinct primes is never zero. -/
theorem primeCombination_ne_zero {ι : Type*} (p : ι → ℕ) (hp : Function.Injective p)
    (s : Finset ι) (hprime : ∀ i ∈ s, (p i).Prime) (k : ι → ℤ) (hk : ∃ i ∈ s, k i ≠ 0) :
    ∑ i ∈ s, k i * Real.log (p i) ≠ 0 := by
  intro h0
  let P : ↥s → Nat.Primes := fun i => ⟨p (i : ι), hprime (i : ι) i.property⟩
  have hPinj : Function.Injective P := fun i j h => Subtype.ext (hp (congrArg Subtype.val h))
  have hli := NestedTorus.primeLog_independent P hPinj
  have hinj := linearIndependent_iff_injective_fintypeLinearCombination.mp hli
  have hq : Fintype.linearCombination ℚ (fun i : ↥s => Real.log ((P i : Nat.Primes) : ℕ))
      (fun i => ((k (i : ι) : ℚ))) = 0 := by
    rw [Fintype.linearCombination_apply]
    calc ∑ i : ↥s, ((k (i : ι) : ℚ) : ℝ) • Real.log ((P i : Nat.Primes) : ℕ) =
        ∑ i : ↥s, ((k (i : ι) : ℝ) * Real.log (p (i : ι))) :=
          Finset.sum_congr rfl fun i _ => by
            push_cast
            rfl
      _ = 0 := by
        rw [Finset.sum_coe_sort s (f := fun i : ι => ((k i : ℤ) : ℝ) * Real.log (p i))]
        exact h0
  obtain ⟨i, hi, hki⟩ := hk
  have h1 : (fun i : ↥s => ((k (i : ι) : ℚ))) = 0 :=
    hinj (show _ = Fintype.linearCombination ℚ _ 0 by rw [hq, map_zero])
  exact hki (Int.cast_eq_zero.mp (congrFun h1 ⟨i, hi⟩))

/-- **THEOREM** (2). The same statement for a finset of primes. -/
theorem primeCombination_ne_zero' (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (k : ℕ → ℤ)
    (hk : ∃ p ∈ s, k p ≠ 0) : ∑ p ∈ s, k p * Real.log p ≠ 0 :=
  primeCombination_ne_zero id Function.injective_id s hs k hk

/-- **DEFINITION**. The character of an integer vector of prime clocks: every clock read with
its multiplicity. -/
def character (s : Finset ℕ) (k : ℕ → ℤ) (t : ℝ) : ℂ :=
  ∏ p ∈ s, Complex.exp (Complex.I * ((k p : ℝ) * Real.log p * t))

theorem character_eq (s : Finset ℕ) (k : ℕ → ℤ) (t : ℝ) :
    character s k t = Complex.exp (Complex.I * ((∑ p ∈ s, k p * Real.log p) * t)) := by
  rw [character]
  simp only [Complex.ofReal_sum, Finset.sum_mul, Finset.mul_sum, Complex.exp_sum,
    Complex.ofReal_mul]

/-- **THEOREM** (2). The time average of a character is `1` for the zero vector and `0` for
every other integer vector of prime clocks. -/
theorem tendsto_timeAvg_character (s : Finset ℕ) (k : ℕ → ℤ) :
    Tendsto (fun T => timeAvg (character s k) T) atTop
      (nhds (if ∑ p ∈ s, k p * Real.log p = 0 then 1 else 0)) := by
  rw [show character s k = fun t : ℝ =>
    Complex.exp (Complex.I * ((∑ p ∈ s, k p * Real.log p) * t)) from funext (character_eq s k)]
  exact tendsto_timeAvg_exp _

/-- **THEOREM** (2). A nonzero integer vector of prime clocks averages to zero. -/
theorem tendsto_timeAvg_character_of_ne_zero (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime)
    (k : ℕ → ℤ) (hk : ∃ p ∈ s, k p ≠ 0) :
    Tendsto (fun T => timeAvg (character s k) T) atTop (nhds 0) := by
  have h := tendsto_timeAvg_character s k
  simp only [primeCombination_ne_zero' s hs k hk, ite_false] at h
  exact h

/-- **THEOREM**. The time line through two distinct prime clocks never closes. It is back at its
starting phase only at `t = 0`. -/
theorem line_returns_only_at_zero {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    {t : ℝ} (a b : ℤ) (ha : t * Real.log p = a) (hb : t * Real.log q = b) : t = 0 := by
  by_contra ht
  have hlog : Real.log p ≠ 0 := (Real.log_pos (by exact_mod_cast Nat.Prime.one_lt hp)).ne'
  have ha0 : a ≠ 0 := fun h => ht ((mul_eq_zero.mp (by rw [ha, h]; simp)).resolve_right hlog)
  have hcomb := primeCombination_ne_zero (fun i : Fin 2 => if i = 0 then p else q)
    (by intro i j h; fin_cases i <;> fin_cases j <;> simp_all) Finset.univ
    (by intro i _; fin_cases i <;> simp [hp, hq]) (fun i => if i = 0 then b else -a)
    ⟨1, Finset.mem_univ 1, by simp [ha0]⟩
  apply hcomb
  rw [Fin.sum_univ_two]
  simp only [ite_eq_right (show (1 : Fin 2) ≠ 0 by decide), ↓reduceIte]
  push_cast
  rw [← ha, ← hb]
  ring

/-- **DEFINITION**. Two clocks with prime periods `p` and `q`. -/
def twoPeriods (p q : ℕ) : Fin 2 → ℕ := fun i => if i = 0 then p else q

/-- **DEFINITION**. The same two clocks read on the logarithmic line. -/
def twoLogs (p q : ℕ) : Fin 2 → ℝ := fun i => if i = 0 then Real.log p else Real.log q

theorem two_periods_pairwise {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    Set.Pairwise (Finset.univ : Finset (Fin 2)) (Nat.Coprime.onFun (twoPeriods p q)) := by
  intro a _ b _ hab
  fin_cases a <;> fin_cases b <;>
    simp_all [twoPeriods, Function.onFun, Nat.coprime_primes hp hq, Nat.coprime_comm]

/-- **THEOREM**. Clocks with two distinct prime periods run together back to zero at the
product and at no earlier positive time. This is `PrimePeriodClocks.first_return_eq_prod`. -/
theorem discrete_returns {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    let N := p * q
    0 < N ∧ (∀ i : ↥(Finset.univ : Finset (Fin 2)),
      PrimePeriodClocks.diagonalClock Finset.univ (twoPeriods p q) N i = 0) ∧
      ∀ t, 0 < t → t < N → ∃ i : ↥(Finset.univ : Finset (Fin 2)),
        PrimePeriodClocks.diagonalClock Finset.univ (twoPeriods p q) t i ≠ 0 := by
  have h := PrimePeriodClocks.first_return_eq_prod Finset.univ (twoPeriods p q)
    (fun i _ => by fin_cases i <;> simp [twoPeriods, hp.pos, hq.pos])
    (two_periods_pairwise hp hq hpq)
  simpa [Fin.prod_univ_two, twoPeriods] using h

/-- **THEOREM**. Integer clocks with distinct prime periods return. The same two clocks read on
the logarithmic line never do: the flow of `NestedTorus` leaves zero for every `t ≠ 0`. -/
theorem log_no_return {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    ∀ t : ℝ, t ≠ 0 → NestedTorus.flow (twoLogs p q) t ≠ 0 := by
  intro t ht h
  have h0 : ((t * Real.log p : ℝ) : AddCircle (1 : ℝ)) = 0 := congrFun h 0
  have h1 : ((t * Real.log q : ℝ) : AddCircle (1 : ℝ)) = 0 := congrFun h 1
  rw [AddCircle.coe_eq_zero_iff] at h0 h1
  obtain ⟨a, ha⟩ := h0
  obtain ⟨b, hb⟩ := h1
  exact ht (line_returns_only_at_zero hp hq hpq a b (by simpa using ha.symm)
    (by simpa using hb.symm))

/-- **DEFINITION**. The prime clocks with period at most `P`. -/
def primeClocks (P : ℕ) : Finset ℕ := (Finset.range (P + 1)).filter Nat.Prime

theorem primeClocks_prime (P : ℕ) : ∀ p ∈ primeClocks P, p.Prime := by
  intro p hp
  exact (Finset.mem_filter.mp hp).2

theorem primeClocks_card (P : ℕ) : (primeClocks P).card = Nat.primeCounting P := by
  rw [primeClocks, Nat.primeCounting, ← Nat.primesBelow_card_eq_primeCounting']
  rfl

/-- **DEFINITION**. The combined reading of every prime clock up to `P`. -/
def primeReading (P : ℕ) (t : ℝ) : ℝ := ∑ p ∈ primeClocks P, Real.cos (t * Real.log p)

theorem tendsto_timeAvg_cos_prod (A B : ℝ) :
    Tendsto (fun T => timeAvg (fun t => Real.cos (t * A) * Real.cos (t * B)) T) atTop
      (nhds (((if A + B = 0 then (1:ℝ) else 0) + (if A - B = 0 then (1:ℝ) else 0)) / 2)) := by
  have hc (C : ℝ) : Continuous (fun t : ℝ => Real.cos (t * C)) := by continuity
  have heq : (fun t : ℝ => Real.cos (t * A) * Real.cos (t * B)) =
      fun t => (Real.cos (t * (A + B)) + Real.cos (t * (A - B))) / 2 := by
    funext t
    have h := Real.two_mul_cos_mul_cos (t * A) (t * B)
    rw [show t * A + t * B = t * (A + B) from by ring,
      show t * A - t * B = t * (A - B) from by ring] at h
    linarith
  have havg : ∀ T : ℝ, timeAvg (fun t => Real.cos (t * A) * Real.cos (t * B)) T =
      (timeAvg (fun t => Real.cos (t * (A + B))) T +
        timeAvg (fun t => Real.cos (t * (A - B))) T) / 2 := by
    intro T
    rw [heq]
    simp only [timeAvg, intervalIntegral.integral_div,
      intervalIntegral.integral_add ((hc (A + B)).intervalIntegrable 0 T)
        ((hc (A - B)).intervalIntegrable 0 T), smul_eq_mul]
    ring
  rw [funext havg]
  exact ((tendsto_timeAvg_cos (A + B)).add (tendsto_timeAvg_cos (A - B))).div_const 2

/-- **THEOREM** (3). The second moment of the reading along time tends to half the number of
prime clocks: the variance of a sum of independent uniform-phase cosines. -/
theorem tendsto_timeAvg_reading_sq (P : ℕ) :
    Tendsto (fun T => timeAvg (fun t => primeReading P t ^ 2) T) atTop
      (nhds ((Nat.primeCounting P : ℝ) / 2)) := by
  have hc (C : ℝ) : Continuous (fun t : ℝ => Real.cos (t * C)) := by continuity
  have key : Tendsto (fun T => timeAvg (fun t => primeReading P t ^ 2) T) atTop
      (nhds (∑ a ∈ primeClocks P, ∑ b ∈ primeClocks P, (if a = b then (1/2 : ℝ) else 0))) := by
    have heq : (fun t => primeReading P t ^ 2) = fun t => ∑ a ∈ primeClocks P, ∑ b ∈ primeClocks P,
        Real.cos (t * Real.log a) * Real.cos (t * Real.log b) := by
      simp only [primeReading, sq, Finset.sum_mul_sum]
    rw [heq]
    apply tendsto_timeAvg_sum
    · intro a ha
      fun_prop
    · intro a ha
      apply tendsto_timeAvg_sum
      · intro b hb
        exact (hc _).mul (hc _)
      · intro b hb
        have hpa : (0:ℝ) < Real.log a :=
          Real.log_pos (by exact_mod_cast Nat.Prime.one_lt (primeClocks_prime P a ha))
        have hpb : (0:ℝ) < Real.log b :=
          Real.log_pos (by exact_mod_cast Nat.Prime.one_lt (primeClocks_prime P b hb))
        have hk := tendsto_timeAvg_cos_prod (Real.log a) (Real.log b)
        have hlim : (((if (Real.log a : ℝ) + Real.log b = 0 then (1:ℝ) else 0) +
              (if (Real.log a : ℝ) - Real.log b = 0 then (1:ℝ) else 0)) / 2) =
            (if a = b then (1/2 : ℝ) else 0) := by
          by_cases hab : a = b
          · subst hab
            have h1 : Real.log a + Real.log a ≠ 0 := by linarith
            simp [h1]
          · have ha0 : (0:ℝ) < a :=
              by exact_mod_cast Nat.Prime.pos (primeClocks_prime P a ha)
            have hb0 : (0:ℝ) < b :=
              by exact_mod_cast Nat.Prime.pos (primeClocks_prime P b hb)
            have hne : Real.log a ≠ Real.log b := fun h =>
              hab (Nat.cast_inj.mp
                (Real.log_injOn_pos (Set.mem_Ioi.mpr ha0) (Set.mem_Ioi.mpr hb0) h))
            rw [ite_eq_right (by linarith), ite_eq_right (sub_ne_zero.mpr hne),
              ite_eq_right hab]
            ring
        rw [hlim] at hk
        exact hk
  have hsum : (∑ a ∈ primeClocks P, ∑ b ∈ primeClocks P, (if a = b then (1/2 : ℝ) else 0)) =
      (Nat.primeCounting P : ℝ) / 2 := by
    simp [Finset.sum_ite_eq, primeClocks_card, div_eq_mul_inv]
  rw [hsum] at key
  exact key

section FourthMoment

open Classical

/-- **DEFINITION**. `true` is the sign `+1` and `false` is the sign `-1`. -/
def signZ (b : Bool) : ℤ := if b then 1 else -1

/-- **DEFINITION**. The net sign of one value in a signed sum of four clocks. -/
def fourCoeff (v : Fin 4 → ℕ) (σ : Fin 4 → Bool) (m : ℕ) : ℤ :=
  ∑ i : Fin 4, if v i = m then signZ (σ i) else 0

/-- **THEOREM** (4). A signed sum of four logarithms is the same sum grouped by value. -/
theorem fourLog_eq_coeff (v : Fin 4 → ℕ) (σ : Fin 4 → Bool) :
    ∑ i : Fin 4, (signZ (σ i) : ℝ) * Real.log (v i) =
      ∑ m ∈ Finset.univ.image v, (fourCoeff v σ m : ℝ) * Real.log m := by
  symm
  calc ∑ m ∈ Finset.univ.image v, (fourCoeff v σ m : ℝ) * Real.log m
      = ∑ m ∈ Finset.univ.image v, ∑ i : Fin 4,
          ((if v i = m then signZ (σ i) else 0 : ℤ) : ℝ) * Real.log m := by
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [fourCoeff, Int.cast_sum, Finset.sum_mul]
    _ = ∑ m ∈ Finset.univ.image v, ∑ i : Fin 4,
          if v i = m then (signZ (σ i) : ℝ) * Real.log m else 0 := by
        simp [Int.cast_ite, Int.cast_zero, ite_mul]
    _ = ∑ i : Fin 4, ∑ m ∈ Finset.univ.image v,
          if m = v i then (signZ (σ i) : ℝ) * Real.log m else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m _ => ?_
        simp [eq_comm]
    _ = ∑ i : Fin 4, (signZ (σ i) : ℝ) * Real.log (v i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_ite_eq']
        simp [Finset.mem_image_of_mem v (Finset.mem_univ i)]

/-- **THEOREM** (4). The signed sum vanishes if and only if every prime's signs cancel. -/
theorem fourLog_eq_zero_iff (v : Fin 4 → ℕ) (hv : ∀ i, (v i).Prime) (σ : Fin 4 → Bool) :
    ∑ i : Fin 4, (signZ (σ i) : ℝ) * Real.log (v i) = 0 ↔
      ∀ m ∈ Finset.univ.image v, fourCoeff v σ m = 0 := by
  constructor
  · intro hzero m hm
    by_contra hne
    have hs : ∀ p ∈ Finset.univ.image v, p.Prime := by
      intro p hp
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
      exact hv i
    exact primeCombination_ne_zero' (Finset.univ.image v) hs (fourCoeff v σ)
      ⟨m, hm, hne⟩ (by rwa [← fourLog_eq_coeff])
  · intro h
    rw [fourLog_eq_coeff]
    exact Finset.sum_eq_zero fun m hm => by rw [h m hm, Int.cast_zero, zero_mul]

theorem signSum_eq_coeffSum (v : Fin 4 → ℕ) (σ : Fin 4 → Bool) :
    ∑ i : Fin 4, signZ (σ i) = ∑ m ∈ Finset.univ.image v, fourCoeff v σ m := by
  symm
  calc ∑ m ∈ Finset.univ.image v, fourCoeff v σ m
      = ∑ m ∈ Finset.univ.image v, ∑ i : Fin 4, if v i = m then signZ (σ i) else 0 := by
        simp [fourCoeff]
    _ = ∑ i : Fin 4, ∑ m ∈ Finset.univ.image v, if m = v i then signZ (σ i) else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m _ => ?_
        simp [eq_comm]
    _ = ∑ i : Fin 4, signZ (σ i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_ite_eq']
        simp [Finset.mem_image_of_mem v (Finset.mem_univ i)]

theorem signSum_eq_card (σ : Fin 4 → Bool) :
    ∑ i : Fin 4, signZ (σ i) =
      2 * ((Finset.univ.filter (fun i => σ i = true)).card : ℤ) - 4 := by
  rw [Fin.sum_univ_four]
  have hcard : (Finset.univ.filter (fun i : Fin 4 => σ i = true)).card =
      (if σ 0 = true then 1 else 0) + (if σ 1 = true then 1 else 0) +
        (if σ 2 = true then 1 else 0) + (if σ 3 = true then 1 else 0) := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter, Fin.sum_univ_four]
  rw [hcard]
  cases h0 : σ 0 <;> cases h1 : σ 1 <;> cases h2 : σ 2 <;> cases h3 : σ 3 <;>
    simp [signZ, h0, h1, h2, h3]

/-- **THEOREM** (4). Fewer or more than two plus signs cannot cancel, so the signed sum of four
prime logarithms vanishes only for a paired pattern of signs. -/
theorem fourLog_ne_zero_of_card_ne_two (v : Fin 4 → ℕ) (hv : ∀ i, (v i).Prime)
    (σ : Fin 4 → Bool) (hσ : (Finset.univ.filter (fun i => σ i = true)).card ≠ 2) :
    ∑ i : Fin 4, (signZ (σ i) : ℝ) * Real.log (v i) ≠ 0 := by
  intro h0
  have hcoeff : ∀ m ∈ Finset.univ.image v, fourCoeff v σ m = 0 :=
    (fourLog_eq_zero_iff v hv σ).mp h0
  have hsum0 : ∑ i : Fin 4, signZ (σ i) = 0 := by
    rw [signSum_eq_coeffSum]
    exact Finset.sum_eq_zero hcoeff
  rw [signSum_eq_card] at hsum0
  have : ((Finset.univ.filter (fun i => σ i = true)).card : ℤ) = 2 := by linarith
  exact hσ (by exact_mod_cast this)

private theorem prime_mul_eq_prime_mul {a b c d : ℕ}
    (ha : a.Prime) (_hb : b.Prime) (hc : c.Prime) (hd : d.Prime) (h : a * b = c * d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have hdiv : a ∣ c * d := by
    rw [← h]
    exact dvd_mul_right _ _
  rcases (Nat.Prime.dvd_mul ha).mp hdiv with hac | had
  · have heq : a = c := (Nat.prime_dvd_prime_iff_eq ha hc).mp hac
    refine Or.inl ⟨heq, ?_⟩
    exact Nat.eq_of_mul_eq_mul_left ha.pos (by simpa [heq] using h)
  · have heq : a = d := (Nat.prime_dvd_prime_iff_eq ha hd).mp had
    refine Or.inr ⟨heq, ?_⟩
    exact Nat.eq_of_mul_eq_mul_left ha.pos (by rw [h, heq, mul_comm])

/-- **THEOREM** (4). Two plus signs and two minus signs on four primes cancel if and only if the
two positive primes are the two negative primes, in either order. -/
theorem pairedLog_eq_zero_iff {a b c d : ℕ}
    (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hd : d.Prime) :
    Real.log a + Real.log b - Real.log c - Real.log d = 0 ↔
      (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have ha0 : (a : ℝ) ≠ 0 := by exact_mod_cast ha.ne_zero
  have hb0 : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne_zero
  have hc0 : (c : ℝ) ≠ 0 := by exact_mod_cast hc.ne_zero
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne_zero
  constructor
  · intro h
    have hlog : Real.log ((a : ℝ) * b) = Real.log ((c : ℝ) * d) := by
      rw [Real.log_mul ha0 hb0, Real.log_mul hc0 hd0]
      linarith
    have hab : (0 : ℝ) < (a : ℝ) * b :=
      mul_pos (by exact_mod_cast ha.pos) (by exact_mod_cast hb.pos)
    have hcd : (0 : ℝ) < (c : ℝ) * d :=
      mul_pos (by exact_mod_cast hc.pos) (by exact_mod_cast hd.pos)
    have hmul : a * b = c * d := by
      exact_mod_cast Real.log_injOn_pos (Set.mem_Ioi.mpr hab) (Set.mem_Ioi.mpr hcd) hlog
    exact prime_mul_eq_prime_mul ha hb hc hd hmul
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> ring


end FourthMoment

/-- **THEOREM** (5). Concentration along the time line (Chebyshev). For every positive margin
`δ`, all large enough `T` have at most a fraction `1 / (2c²) + δ` of the interval `0 < t ≤ T`
on which the reading exceeds `c √π(P)`. -/
theorem concentration (P : ℕ) {c : ℝ} (hc : 0 < c) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ T in atTop, volume {t | t ∈ Set.Ioc 0 T ∧
      c * Real.sqrt (Nat.primeCounting P : ℝ) < |primeReading P t|} ≤
      volume (Set.Ioc 0 T) * ENNReal.ofReal (1 / (2 * c ^ 2) + δ) := by
  filter_upwards [eventually_atTop.2 ⟨(1:ℝ), fun T hT => hT⟩,
    (tendsto_timeAvg_reading_sq P).eventually (Iio_mem_nhds
      (show (Nat.primeCounting P : ℝ) / 2 < (Nat.primeCounting P : ℝ) / 2 + δ * c ^ 2 by
        have hpos : 0 < δ * c ^ 2 := mul_pos hδ (sq_pos_of_pos hc)
        linarith))] with T hT havg
  have hT0 : 0 < T := lt_of_lt_of_le zero_lt_one hT
  rcases Nat.eq_zero_or_pos (Nat.primeCounting P) with hn | hn
  · have he : primeClocks P = ∅ := by
      have hne : ∀ p, p ∉ primeClocks P := by
        intro p hp
        have h1 : (primeClocks P).card ≠ 0 := Finset.card_ne_zero_of_mem hp
        rw [primeClocks_card] at h1
        exact absurd hn h1
      exact Finset.ext fun p => by simp [hne p]
    have hz : ∀ t, primeReading P t = 0 := by simp [primeReading, he]
    simp [hz, hn]
  set A : Set ℝ := {t | t ∈ Set.Ioc (0:ℝ) T ∧
    c * Real.sqrt (Nat.primeCounting P : ℝ) < |primeReading P t|} with hA
  have hcontR : Continuous (primeReading P) := by
    unfold primeReading
    fun_prop
  have hcont : Continuous (fun t => primeReading P t ^ 2) := hcontR.pow 2
  have hmeas : MeasurableSet A := by
    rw [hA]
    have hpre : MeasurableSet {t : ℝ |
        c * Real.sqrt (Nat.primeCounting P : ℝ) < |primeReading P t|} :=
      measurableSet_lt measurable_const hcontR.abs.measurable
    have hinter : {t : ℝ | t ∈ Set.Ioc (0 : ℝ) T ∧
        c * Real.sqrt (Nat.primeCounting P : ℝ) < |primeReading P t|} =
        Set.Ioc (0 : ℝ) T ∩
          {t | c * Real.sqrt (Nat.primeCounting P : ℝ) < |primeReading P t|} := by
      ext t
      simp
    rw [hinter]
    exact measurableSet_Ioc.inter hpre
  have hsub : A ⊆ Set.Ioc (0:ℝ) T := fun x hx => hx.1
  have hfinite : volume A ≠ ⊤ := by
    have hle : volume A ≤ volume (Set.Ioc (0:ℝ) T) := MeasureTheory.measure_mono hsub
    rw [Real.volume_Ioc] at hle
    exact (lt_of_le_of_lt hle (by simp)).ne
  have hint : MeasureTheory.IntegrableOn (fun x => primeReading P x ^ 2) A volume :=
    (hcont.intervalIntegrable 0 T).1.mono_set hsub
  have h1 : volume.real A • (c * Real.sqrt (Nat.primeCounting P : ℝ)) ^ 2 ≤
      ∫ x in A, primeReading P x ^ 2 :=
    MeasureTheory.setIntegral_ge_of_const_le hmeas hfinite
      (fun x hx => by
        have hle : c * Real.sqrt (Nat.primeCounting P : ℝ) ≤ |primeReading P x| := le_of_lt hx.2
        calc (c * Real.sqrt (Nat.primeCounting P : ℝ)) ^ 2
            ≤ |primeReading P x| ^ 2 :=
              (sq_le_sq₀ (by positivity) (abs_nonneg _)).mpr hle
          _ = primeReading P x ^ 2 := sq_abs _) hint
  have h2 : (∫ x in A, primeReading P x ^ 2) ≤ ∫ x in Set.Ioc (0:ℝ) T, primeReading P x ^ 2 :=
    MeasureTheory.setIntegral_mono_set (hcont.intervalIntegrable 0 T).1
      (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall hsub)
  have h3 : (∫ x in Set.Ioc (0:ℝ) T, primeReading P x ^ 2) =
      T • timeAvg (fun t => primeReading P t ^ 2) T := by
    rw [timeAvg, intervalIntegral.integral_of_le hT0.le, smul_smul, mul_inv_cancel₀ hT0.ne',
      one_smul]
  have h4 : (volume A).toReal * (c * Real.sqrt (Nat.primeCounting P : ℝ)) ^ 2 ≤
      T * timeAvg (fun t => primeReading P t ^ 2) T := by
    calc (volume A).toReal * (c * Real.sqrt (Nat.primeCounting P : ℝ)) ^ 2 =
        volume.real A • (c * Real.sqrt (Nat.primeCounting P : ℝ)) ^ 2 := by
          rw [measureReal_def, smul_eq_mul]
      _ ≤ ∫ x in A, primeReading P x ^ 2 := h1
      _ ≤ ∫ x in Set.Ioc (0:ℝ) T, primeReading P x ^ 2 := h2
      _ = T • timeAvg (fun t => primeReading P t ^ 2) T := h3
      _ = T * timeAvg (fun t => primeReading P t ^ 2) T := (smul_eq_mul _ _)
  have hc2 : 0 < c ^ 2 := sq_pos_of_pos hc
  have hnR : (0 : ℝ) < Nat.primeCounting P := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ Nat.primeCounting P := by exact_mod_cast hn
  have hsq : (c * Real.sqrt (Nat.primeCounting P : ℝ)) ^ 2 =
      c ^ 2 * (Nat.primeCounting P : ℝ) := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  have h6 : (volume A).toReal ≤ T * (1 / (2 * c ^ 2) + δ) := by
    set n : ℝ := (Nat.primeCounting P : ℝ)
    have hden : 0 < c ^ 2 * n := mul_pos hc2 hnR
    have hstep : (volume A).toReal * (c ^ 2 * n) ≤ T * (n / 2 + δ * c ^ 2 * n) := by
      calc (volume A).toReal * (c ^ 2 * n)
          = (volume A).toReal * (c * Real.sqrt n) ^ 2 := by rw [← hsq]
        _ ≤ T * timeAvg (fun t => primeReading P t ^ 2) T := h4
        _ ≤ T * (n / 2 + δ * c ^ 2) := mul_le_mul_of_nonneg_left havg.le hT0.le
        _ ≤ T * (n / 2 + δ * c ^ 2 * n) := by
            refine mul_le_mul_of_nonneg_left ?_ hT0.le
            have hinc : δ * c ^ 2 ≤ δ * c ^ 2 * n := by
              calc δ * c ^ 2 = δ * c ^ 2 * 1 := by ring
                _ ≤ δ * c ^ 2 * n := mul_le_mul_of_nonneg_left hn1 (mul_nonneg hδ.le hc2.le)
            linarith
    have hident : T * (n / 2 + δ * c ^ 2 * n) =
        (T * (1 / (2 * c ^ 2) + δ)) * (c ^ 2 * n) := by
      field_simp
    rw [hident] at hstep
    exact (mul_le_mul_iff_of_pos_right hden).mp hstep
  have hle : volume A ≤ ENNReal.ofReal (T * (1 / (2 * c ^ 2) + δ)) := by
    rw [← ENNReal.toReal_le_toReal hfinite ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (mul_nonneg hT0.le (by positivity))]
    exact h6
  rw [Real.volume_Ioc, sub_zero]
  calc volume A ≤ ENNReal.ofReal (T * (1 / (2 * c ^ 2) + δ)) := hle
    _ = ENNReal.ofReal T * ENNReal.ofReal (1 / (2 * c ^ 2) + δ) :=
      ENNReal.ofReal_mul hT0.le

#print axioms timeAvg_const
#print axioms timeAvg_add
#print axioms timeAvg_sum
#print axioms tendsto_timeAvg_sum
#print axioms tendsto_timeAvg_zero_of_bound
#print axioms tendsto_timeAvg_exp
#print axioms tendsto_timeAvg_cos
#print axioms primeCombination_ne_zero
#print axioms primeCombination_ne_zero'
#print axioms character_eq
#print axioms tendsto_timeAvg_character
#print axioms tendsto_timeAvg_character_of_ne_zero
#print axioms line_returns_only_at_zero
#print axioms two_periods_pairwise
#print axioms discrete_returns
#print axioms log_no_return
#print axioms primeClocks_prime
#print axioms primeClocks_card
#print axioms tendsto_timeAvg_cos_prod
#print axioms tendsto_timeAvg_reading_sq
#print axioms fourLog_eq_coeff
#print axioms fourLog_eq_zero_iff
#print axioms signSum_eq_coeffSum
#print axioms signSum_eq_card
#print axioms fourLog_ne_zero_of_card_ne_two
#print axioms pairedLog_eq_zero_iff
#print axioms concentration

end

end Unification.TimeLineHull
