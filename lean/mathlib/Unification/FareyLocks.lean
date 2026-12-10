import Unification.PrimePeriodClocks
import Mathlib.Algebra.ContinuedFractions.Computation.Approximations
import Mathlib.Algebra.ContinuedFractions.Computation.ApproximationCorollaries
import Mathlib.Analysis.SpecificLimits.Fibonacci
import Mathlib.Data.Int.Fib.Lemmas
import Mathlib.Tactic

/-!
# Farey locks: the golden ratio as prime separation for two clocks

Real clocks cannot have exactly independent frequency ratios. The best they can do is a ratio
far from every fraction. The golden ratio is the extreme case. Its best fractional approximations
are ratios of consecutive Fibonacci numbers, and those are always coprime, so at every precision
a golden pair behaves like a coprime, prime-separated pair whose joint cycle is as long as
possible. Each finer approximation is a longer coprime cycle. Locks are organised by the Farey
tree, and a continued fraction is a path down it.

That reading is not a theorem. The arithmetic it sits on is proved here.

A ratio near a fraction with a small denominator is a lock, and the fraction names it. A ratio
far from every such fraction is slow to lock. A clock builder cannot hit an irrational ratio, so
the question is which approximating sequence to use. The golden one, `fib (n + 1) / fib n`, never
repeats a reduced pair, because consecutive Fibonacci numbers are coprime, and at every stage the
two periods form a coprime two-clock cycle (`golden_pair_single_cycle`) that strictly lengthens
(`golden_cycle_strict_mono`).

The same sequence is where three classical structures meet. Cassini's identity makes consecutive
convergents Farey neighbours, and the next convergent is their mediant
(`golden_next_is_mediant`), so the sequence is a path in the tree of mediants. The continued
fraction of φ has every partial quotient equal to one, and its convergents are these ratios
(`goldenRatio_partialQuotients`, `goldenRatio_convs`). And φ is hard to approximate by
fractions: the error of any fraction `p / q` is at least a fixed multiple of `1 / q ^ 2`
(`goldenRatio_badly_approximable`).

**BRIDGE** (Hurwitz 1891, Mathematische Annalen 39, 279–284). For every irrational α infinitely
many `p / q` satisfy `|α − p / q| < 1 / (√5 · q²)`, and `1 / √5` cannot be improved: for any
larger constant the golden ratio has only finitely many such fractions. The sharp constant is
cited, not proved. The constant proved here is `1 / (1 + √5)`.

**BRIDGE** (Arnold tongues and the Farey tree). For a periodically driven oscillator the locked
regions in the frequency–coupling plane, the Arnold tongues, are ordered by the Farey tree: the
tongue of a mediant sits between the tongues of its parents. Of the quasiperiodic states that
survive small perturbation, the one with golden winding number is the last to break as the
coupling rises (Greene 1979). At that breakup the critical circle map with golden winding number
shows universal scaling (Shenker 1982; Feigenbaum, Kadanoff and Shenker 1982).

**THESIS**. Biological rhythm hierarchies use small whole-number locks where levels couple and
noble ratios where they must stay independent. Examples: phyllotaxis via Douady and Couder 1992;
proposed φ-spaced EEG bands, which are contested.

## REPORT

**THEOREM**. Coprime locks. For `n ≥ 1` the periods `fib n` and `fib (n + 1)` are coprime. The
pair has a single joint cycle of length `fib n * fib (n + 1)`, returns at no earlier positive
time, visits every joint phase exactly once and fills its whole phase torus. The cycles strictly
lengthen.

**THEOREM**. Convergence. `fib (n + 1) / fib n → φ`. The error is exact:
`fib (n + 1) / fib n − φ = ψ ^ n / fib n`, where `ψ = 1 − φ` is the conjugate root, so the
convergents alternate about φ, the odd ones below and the even ones above.

**THEOREM**. Bad approximation. `|φ − p / q| ≥ 1 / ((1 + √5) q²)` for every integer `p` and
`q ≥ 1`. The proof uses the minimal polynomial `X² − X − 1`. It has no rational root, so
`p² − pq − q²` is a nonzero integer, and `p² / q² − p / q − 1 = (p / q − φ) (p / q + φ − 1)`.
The golden convergents stay within that factor of the bound: for denominator `q = fib n` their
error lies between `1 / ((1 + √5) q²)` and `1 / q²`.

**THEOREM**. Cassini's identity: `fib (n + 1) * fib (n − 1) − fib n ^ 2 = (−1) ^ n` for `n ≥ 1`.
Hence consecutive convergents are Farey neighbours, meaning their cross determinant is `1` or
`−1`. Between two Farey neighbours with positive denominators `b` and `d`, the mediant lies
strictly, every other fraction in between has denominator greater than `b + d`, and the mediant
is the only one whose denominator equals `b + d`. The next convergent is the mediant of the two
before it, so between two consecutive convergents the only fraction of least denominator is the
next convergent.

**THEOREM**. Continued fraction. The continued fraction of φ is `[1; 1, 1, …]`: every partial
quotient is one and its `n`th convergent is `fib (n + 2) / fib (n + 1)`. The convergent
denominators of φ are `fib (n + 1)`, and no continued fraction that has an `n`th convergent has a
smaller one, so φ is the extreme case.

The proofs use `Nat.fib_coprime_fib_succ`, `PrimePeriodClocks.first_return_eq_prod` and
`PrimePeriodClocks.visits_each_phase_once`, `Real.fib_succ_sub_goldenRatio_mul_fib`,
`Real.coe_fib_eq`, `Real.goldenRatio_irrational`, `Real.goldenConj_irrational`,
`Int.fib_succ_mul_fib_pred_sub_fib_sq`, `GenContFract.of_s_succ`, `GenContFract.conts_recurrence`,
`GenContFract.abs_sub_convs_le` and `GenContFract.succ_nth_fib_le_of_nth_den`. The limit of the
ratios is proved from Binet's formula. "The Stern–Brocot tree" names the tree of mediants. That
naming, Hurwitz's constant and the circle-map results are **BRIDGE**.
-/

namespace Unification.FareyLocks

open scoped BigOperators
open scoped Topology
open scoped goldenRatio
open Filter PrimePeriodClocks

noncomputable section

/-- **DEFINITION**. Periods of the golden pair at stage `n`. -/
def goldenPeriods (n : ℕ) : Fin 2 → ℕ := ![Nat.fib n, Nat.fib (n + 1)]

/-- **DEFINITION**. The joint cycle length of the golden pair: `fib n * fib (n + 1)`. -/
def goldenCycle (n : ℕ) : ℕ := Nat.fib n * Nat.fib (n + 1)

/-- **DEFINITION**. The `n`th convergent of the golden ratio: `fib (n + 1) / fib n`. -/
def goldenConvergent (n : ℕ) : ℝ := (Nat.fib (n + 1) : ℝ) / Nat.fib n

/-- **DEFINITION**. The integer pairs `(a, b)` and `(c, d)` are Farey neighbours when their
cross determinant `a * d − b * c` is `1` or `−1`. -/
def FareyNeighbours (a b c d : ℤ) : Prop := |a * d - b * c| = 1

private theorem fib_pos_of_one_le {n : ℕ} (hn : 1 ≤ n) : 0 < Nat.fib n :=
  Nat.fib_pos.2 (by omega)

private theorem fin_two_pairwise {r : Fin 2 → Fin 2 → Prop} (h01 : r 0 1) (h10 : r 1 0) :
    Set.Pairwise (Finset.univ : Finset (Fin 2)) r := by
  intro i _ j _ hij
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact h01
  · exact h10
  · exact absurd rfl hij

private theorem goldenPeriods_pos (n : ℕ) (hn : 1 ≤ n) :
    ∀ i ∈ Finset.univ, 0 < goldenPeriods n i := by
  intro i _
  fin_cases i <;> simp [goldenPeriods, fib_pos_of_one_le hn]

private theorem goldenPeriods_coprime (n : ℕ) :
    Set.Pairwise (Finset.univ : Finset (Fin 2)) (Nat.Coprime.onFun (goldenPeriods n)) :=
  fin_two_pairwise (Nat.fib_coprime_fib_succ n) (Nat.fib_coprime_fib_succ n).symm

private theorem prod_goldenPeriods (n : ℕ) :
    (∏ i ∈ Finset.univ, goldenPeriods n i) = goldenCycle n := by
  simp [goldenCycle, goldenPeriods, Fin.prod_univ_two]

/-! ### Coprime locks -/

/-- **THEOREM**. Consecutive Fibonacci numbers are coprime. -/
theorem golden_coprime (n : ℕ) : Nat.Coprime (Nat.fib n) (Nat.fib (n + 1)) :=
  Nat.fib_coprime_fib_succ n

/-- **THEOREM**. For `n ≥ 1` the golden pair is a single cycle. The joint state is back at the
start at `fib n * fib (n + 1)` and at no earlier positive time. -/
theorem golden_pair_single_cycle (n : ℕ) (hn : 1 ≤ n) :
    0 < goldenCycle n ∧
      (∀ i : ↥(Finset.univ : Finset (Fin 2)),
        diagonalClock Finset.univ (goldenPeriods n) (goldenCycle n) i = 0) ∧
      ∀ t, 0 < t → t < goldenCycle n → ∃ i : ↥(Finset.univ : Finset (Fin 2)),
        diagonalClock Finset.univ (goldenPeriods n) t i ≠ 0 := by
  have h := PrimePeriodClocks.first_return_eq_prod Finset.univ (goldenPeriods n)
    (goldenPeriods_pos n hn) (goldenPeriods_coprime n)
  rwa [prod_goldenPeriods] at h

/-- **THEOREM**. The golden pair visits each joint phase exactly once per cycle. -/
theorem golden_pair_visits_each_phase_once (n : ℕ) (hn : 1 ≤ n)
    (θ : PhaseTorus Finset.univ (goldenPeriods n)) :
    ∃ t : ℕ, t < goldenCycle n ∧ diagonalClock Finset.univ (goldenPeriods n) t = θ ∧
      ∀ u : ℕ, u < goldenCycle n → diagonalClock Finset.univ (goldenPeriods n) u = θ → u = t := by
  simpa only [prod_goldenPeriods] using
    PrimePeriodClocks.visits_each_phase_once Finset.univ (goldenPeriods n)
      (goldenPeriods_pos n hn) (goldenPeriods_coprime n) θ

/-- **THEOREM**. One thread of the golden pair fills its whole phase torus. -/
theorem golden_pair_fills_torus (n : ℕ) (hn : 1 ≤ n) :
    Set.range (diagonalClock Finset.univ (goldenPeriods n)) = Set.univ := by
  rw [Set.range_eq_univ]
  intro θ
  obtain ⟨t, _, h, _⟩ := golden_pair_visits_each_phase_once n hn θ
  exact ⟨t, h⟩

/-- **THEOREM**. Each finer approximation is a strictly longer cycle. -/
theorem golden_cycle_strict_mono (n : ℕ) (hn : 1 ≤ n) : goldenCycle n < goldenCycle (n + 1) := by
  have h1 : 0 < Nat.fib (n + 1) := fib_pos_of_one_le (by omega)
  have h2 : Nat.fib n < Nat.fib (n + 2) := by
    rw [Nat.fib_add_two]
    exact Nat.lt_add_of_pos_right h1
  unfold goldenCycle
  calc
    Nat.fib n * Nat.fib (n + 1) < Nat.fib (n + 2) * Nat.fib (n + 1) :=
      Nat.mul_lt_mul_of_pos_right h2 h1
    _ = Nat.fib (n + 1) * Nat.fib (n + 2) := Nat.mul_comm _ _

/-! ### Convergence to the golden ratio -/

/-- **THEOREM**. The exact error of the `n`th convergent:
`fib (n + 1) / fib n − φ = ψ ^ n / fib n`, where `ψ = 1 − φ` is the conjugate root. -/
theorem goldenConvergent_sub_goldenRatio (n : ℕ) (hn : 1 ≤ n) :
    goldenConvergent n - φ = ψ ^ n / (Nat.fib n : ℝ) := by
  have h := Real.fib_succ_sub_goldenRatio_mul_fib n
  have hp : (0 : ℝ) < Nat.fib n := by exact_mod_cast fib_pos_of_one_le hn
  have e : ψ ^ n / (Nat.fib n : ℝ) = goldenConvergent n - φ := by
    unfold goldenConvergent
    refine (div_eq_iff hp.ne').2 ?_
    rw [sub_mul, div_mul_cancel₀ _ hp.ne']
    linarith
  exact e.symm

private theorem abs_goldenConj_pow_pos (n : ℕ) : 0 < |ψ| ^ n :=
  pow_pos (abs_pos.2 Real.goldenConj_ne_zero) n

private theorem goldenConj_pow (n : ℕ) : ψ ^ n = (-1) ^ n * |ψ| ^ n := by
  have hneg : (-1 : ℝ) * |ψ| = ψ := by
    rw [abs_of_neg Real.goldenConj_neg]
    ring
  calc
    ψ ^ n = ((-1 : ℝ) * |ψ|) ^ n := by rw [hneg]
    _ = (-1) ^ n * |ψ| ^ n := mul_pow _ _ _

private theorem goldenConvergent_pos_error (n : ℕ) (hn : 1 ≤ n) :
    0 < |ψ| ^ n / (Nat.fib n : ℝ) :=
  div_pos (abs_goldenConj_pow_pos n) (by exact_mod_cast fib_pos_of_one_le hn)

private theorem neg_convergent_error (n : ℕ) :
    (-1 : ℝ) * |ψ| ^ n / (Nat.fib n : ℝ) = -(|ψ| ^ n / (Nat.fib n : ℝ)) := by
  ring

/-- **THEOREM**. The convergents alternate about φ: the odd ones lie below. -/
theorem goldenConvergent_lt_goldenRatio_iff_odd (n : ℕ) (hn : 1 ≤ n) :
    goldenConvergent n < φ ↔ Odd n := by
  have e := goldenConvergent_sub_goldenRatio n hn
  rw [goldenConj_pow] at e
  have hpos := goldenConvergent_pos_error n hn
  constructor
  · intro h
    have hlt : goldenConvergent n - φ < 0 := sub_lt_zero.2 h
    rw [e] at hlt
    rcases Nat.even_or_odd n with he | ho
    · rw [he.neg_one_pow, one_mul] at hlt
      linarith
    · exact ho
  · intro ho
    have hlt : goldenConvergent n - φ < 0 := by
      rw [e, ho.neg_one_pow, neg_convergent_error]
      linarith
    linarith

/-- **THEOREM**. The convergents alternate about φ: the even ones lie above. -/
theorem goldenRatio_lt_goldenConvergent_iff_even (n : ℕ) (hn : 1 ≤ n) :
    φ < goldenConvergent n ↔ Even n := by
  have e := goldenConvergent_sub_goldenRatio n hn
  rw [goldenConj_pow] at e
  have hpos := goldenConvergent_pos_error n hn
  constructor
  · intro h
    have hpos' : 0 < goldenConvergent n - φ := sub_pos.2 h
    rw [e] at hpos'
    rcases Nat.even_or_odd n with he | ho
    · exact he
    · rw [ho.neg_one_pow, neg_convergent_error] at hpos'
      linarith
  · intro he
    have hpos' : 0 < goldenConvergent n - φ := by
      rw [e, he.neg_one_pow, one_mul]
      linarith
    linarith

/-- **THEOREM**. The convergents tend to φ. The proof runs through Binet's formula
`fib n = (φ ^ n − ψ ^ n) / √5` and `|ψ / φ| < 1`. -/
theorem tendsto_goldenConvergent : Tendsto goldenConvergent atTop (𝓝 φ) := by
  have h₁ : ∀ n, goldenConvergent n = (φ - ψ * (ψ / φ) ^ n) / (1 - (ψ / φ) ^ n) := by
    intro n
    simp only [goldenConvergent, Real.coe_fib_eq, pow_succ, div_pow]
    field
  have habs : |ψ / φ| < 1 := by
    rw [abs_div, div_lt_one (abs_pos.2 Real.goldenRatio_ne_zero),
      abs_of_pos Real.goldenRatio_pos, abs_lt]
    constructor <;> linarith [Real.neg_one_lt_goldenConj, Real.goldenConj_neg,
      Real.one_lt_goldenRatio]
  have h₂ := tendsto_pow_atTop_nhds_zero_of_abs_lt_one (r := ψ / φ) habs
  rw [show φ = (φ - ψ * 0) / (1 - 0) by ring, funext h₁]
  exact (h₂.const_mul ψ).const_sub φ |>.div (h₂.const_sub 1) (by simp)

/-! ### Bad approximation -/

private theorem goldenRatio_sq' : φ * φ = φ + 1 := by
  rw [← sq]
  exact Real.goldenRatio_sq

/-- **THEOREM**. φ is badly approximable. No fraction `p / q` with `q ≥ 1` is closer to φ than
`1 / ((1 + √5) q²)`. -/
theorem goldenRatio_badly_approximable (p q : ℤ) (hq : 1 ≤ q) :
    1 / ((1 + √5) * (q : ℝ) ^ 2) ≤ |φ - (p : ℝ) / q| := by
  have hs5 : (0 : ℝ) < √5 := Real.sqrt_pos.2 (by norm_num)
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  have hq0' : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hq1 : (1 : ℝ) ≤ (q : ℝ) ^ 2 := by
    have ha : (1 : ℝ) ≤ |(q : ℝ)| := by
      exact_mod_cast Int.one_le_abs (z := q) (by omega)
    have hs := sq_abs (q : ℝ)
    nlinarith
  set x := (p : ℝ) / q with hx
  have hs5sq : (0 : ℝ) ≤ √5 := Real.sqrt_nonneg 5
  -- The minimal polynomial has no rational root.
  have hf : (x - φ) * (x + φ - 1) = x ^ 2 - x - 1 := by
    nlinarith [goldenRatio_sq', Real.sq_sqrt hs5sq]
  have hroot : x ^ 2 - x - 1 ≠ 0 := by
    intro h0
    rcases mul_eq_zero.mp (hf ▸ h0) with hφ | hψ
    · have h : φ = x := (sub_eq_zero.mp hφ).symm
      refine Real.goldenRatio_irrational ⟨(p : ℚ) / (q : ℚ), ?_⟩
      rw [h, hx, Rat.cast_div]
      simp
    · have h1 : 1 - φ = ψ := Real.one_sub_goldenConj
      have hxψ : x = 1 - φ := by linarith
      refine Real.goldenConj_irrational ⟨(p : ℚ) / (q : ℚ), ?_⟩
      rw [← h1, ← hxψ, hx, Rat.cast_div]
      simp
  -- `p² − pq − q²` is a nonzero integer, so it is at least one in absolute value.
  have hval : x ^ 2 - x - 1 = ((p * p - p * q - q * q : ℤ) : ℝ) / (q : ℝ) ^ 2 := by
    rw [hx]
    field_simp
    push_cast
    ring
  have hN : (p * p - p * q - q * q : ℤ) ≠ 0 := by
    intro h0
    apply hroot
    rw [hval, h0]
    simp
  have hN1 : (1 : ℝ) ≤ |((p * p - p * q - q * q : ℤ) : ℝ)| := by
    exact_mod_cast Int.one_le_abs hN
  have hsplit : |x ^ 2 - x - 1| = |φ - x| * |x + φ - 1| := by
    have he : (φ - x) * (x + φ - 1) = -((x - φ) * (x + φ - 1)) := by ring
    rw [← hf, ← abs_mul, he, abs_neg]
  have hsum : |x + φ - 1| ≤ |φ - x| + √5 := by
    have hroot2 : (2 : ℝ) * φ - 1 = √5 := by
      linarith [Real.goldenRatio_sub_goldenConj, Real.one_sub_goldenRatio]
    rw [show x + φ - 1 = (x - φ) + ((2 : ℝ) * φ - 1) by ring]
    calc
      |x - φ + ((2 : ℝ) * φ - 1)| ≤ |x - φ| + |(2 : ℝ) * φ - 1| := abs_add_le _ _
      _ = |φ - x| + √5 := by rw [hroot2, abs_sub_comm, abs_of_nonneg hs5.le]
  have habs : |x ^ 2 - x - 1| =
      |((p * p - p * q - q * q : ℤ) : ℝ)| / (q : ℝ) ^ 2 := by
    rw [hval, abs_div, abs_of_pos (sq_pos_of_pos hq0')]
  have hkey : (1 : ℝ) ≤ |φ - x| * |x + φ - 1| * (q : ℝ) ^ 2 := by
    calc
      (1 : ℝ) ≤ |((p * p - p * q - q * q : ℤ) : ℝ)| := hN1
      _ = |((p * p - p * q - q * q : ℤ) : ℝ)| / (q : ℝ) ^ 2 * (q : ℝ) ^ 2 :=
        (div_mul_cancel₀ _ (pow_ne_zero 2 hq0)).symm
      _ = |x ^ 2 - x - 1| * (q : ℝ) ^ 2 := by rw [← habs]
      _ = |φ - x| * |x + φ - 1| * (q : ℝ) ^ 2 := by rw [hsplit]
  have hd0 : (0 : ℝ) < (1 + √5) * (q : ℝ) ^ 2 := by positivity
  rcases lt_or_ge |φ - x| 1 with hlt | hge
  · apply (div_le_iff₀ hd0).2
    have hE : |x + φ - 1| ≤ √5 + 1 := by linarith [abs_nonneg (φ - x : ℝ)]
    have hnonneg : 0 ≤ |φ - x| * (q : ℝ) ^ 2 := mul_nonneg (abs_nonneg _) (sq_nonneg _)
    have hmono : |φ - x| * |x + φ - 1| * (q : ℝ) ^ 2 ≤ |φ - x| * (√5 + 1) * (q : ℝ) ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left hE hnonneg]
    calc
      (1 : ℝ) ≤ |φ - x| * |x + φ - 1| * (q : ℝ) ^ 2 := hkey
      _ ≤ |φ - x| * (√5 + 1) * (q : ℝ) ^ 2 := hmono
      _ = |φ - x| * ((1 + √5) * (q : ℝ) ^ 2) := by ring
  · apply (div_le_iff₀ hd0).2
    calc
      (1 : ℝ) ≤ |φ - x| := hge
      _ ≤ |φ - x| * ((1 + √5) * (q : ℝ) ^ 2) := by
        rw [mul_comm]
        refine le_mul_of_one_le_left (abs_nonneg _) ?_
        calc
          (1 : ℝ) = 1 * 1 := (mul_one 1).symm
          _ ≤ (1 + √5) * (q : ℝ) ^ 2 := mul_le_mul (by linarith) hq1 (by linarith)
            (by linarith)

/-- **THEOREM**. φ is badly approximable: some `c > 0` has `c / q² ≤ |φ − p / q|` for every
integer `p` and `q ≥ 1`. -/
theorem exists_badly_approximable :
    ∃ c : ℝ, 0 < c ∧ ∀ p q : ℤ, 1 ≤ q → c / (q : ℝ) ^ 2 ≤ |φ - (p : ℝ) / q| := by
  refine ⟨1 / (1 + √5), by positivity, fun p q hq => ?_⟩
  rw [div_div]
  exact goldenRatio_badly_approximable p q hq

/-! ### Farey neighbours -/

/-- **THEOREM**. Cassini's identity, forward form:
`fib (n + 2) * fib n − fib (n + 1) ^ 2 = (−1) ^ (n + 1)`. -/
theorem cassini (n : ℕ) :
    ((Nat.fib (n + 2) : ℤ) * Nat.fib n - (Nat.fib (n + 1) : ℤ) ^ 2) = (-1) ^ (n + 1) := by
  have h := Int.fib_succ_mul_fib_pred_sub_fib_sq ((n + 1 : ℕ) : ℤ)
  rw [show ((n + 1 : ℕ) : ℤ) + 1 = ((n + 2 : ℕ) : ℤ) from by omega,
    show ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) from by omega, Int.natAbs_natCast, Int.fib_natCast,
    Int.fib_natCast, Int.fib_natCast] at h
  exact h

/-- **THEOREM**. Cassini's identity: `fib (n + 1) * fib (n − 1) − fib n ^ 2 = (−1) ^ n` for
`n ≥ 1`. -/
theorem cassini_pred (n : ℕ) (hn : 1 ≤ n) :
    ((Nat.fib (n + 1) : ℤ) * Nat.fib (n - 1) - (Nat.fib n : ℤ) ^ 2) = (-1) ^ n := by
  have h := Int.fib_succ_mul_fib_pred_sub_fib_sq (n : ℤ)
  rw [show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) from by omega,
    show (n : ℤ) - 1 = ((n - 1 : ℕ) : ℤ) from by omega, Int.natAbs_natCast, Int.fib_natCast,
    Int.fib_natCast, Int.fib_natCast] at h
  exact h

private theorem abs_det_eq {u : ℤ} (h : |u| = 1) : u = 1 ∨ u = -1 := by
  rcases le_total 0 u with hu | hu
  · rw [abs_of_nonneg hu] at h
    exact Or.inl h
  · rw [abs_of_nonpos hu] at h
    exact Or.inr (by linarith)

private theorem FareyNeighbours.symm {a b c d : ℤ} (h : FareyNeighbours a b c d) :
    FareyNeighbours c d a b := by
  unfold FareyNeighbours at h ⊢
  have e : c * b - d * a = -(a * d - b * c) := by ring
  rw [e, abs_neg]
  exact h

private theorem farey_det_eq {a b c d : ℤ} (hb : 0 < b) (hd : 0 < d)
    (h : FareyNeighbours a b c d) {x : ℚ} (hx1 : (a : ℚ) / b < x) (hx2 : x < (c : ℚ) / d) :
    b * c - a * d = 1 := by
  have hlt : a * d < c * b := by
    exact_mod_cast (div_lt_div_iff₀ (by exact_mod_cast hb) (by exact_mod_cast hd)).1
      (hx1.trans hx2)
  unfold FareyNeighbours at h
  rcases abs_det_eq h with h' | h'
  · nlinarith
  · nlinarith

/-- **THEOREM**. Between two Farey neighbours `a / b < c / d` with positive denominators the
mediant lies strictly, and it is a Farey neighbour of each of them. -/
theorem farey_mediant {a b c d : ℤ} (hb : 0 < b) (hd : 0 < d) (h : b * c - a * d = 1) :
    ((a : ℚ) / b < ((a + c : ℚ)) / (b + d) ∧ ((a + c : ℚ)) / (b + d) < (c : ℚ) / d) ∧
      (FareyNeighbours a b (a + c) (b + d) ∧ FareyNeighbours (a + c) (b + d) c d) := by
  have hbd : 0 < b + d := by omega
  have hleft : a * (b + d) - b * (a + c) = a * d - b * c := by ring
  have hright : (a + c) * d - (b + d) * c = a * d - b * c := by ring
  have hi1 : a * (b + d) < (a + c) * b := by nlinarith [h]
  have hi2 : (a + c) * d < c * (b + d) := by nlinarith [h]
  have hz : a * d - b * c = -1 := by linarith
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [div_lt_div_iff₀ (by exact_mod_cast hb) (by exact_mod_cast hbd)]
    exact_mod_cast hi1
  · rw [div_lt_div_iff₀ (by exact_mod_cast hbd) (by exact_mod_cast hd)]
    exact_mod_cast hi2
  · unfold FareyNeighbours
    rw [hleft, hz]
    simp
  · unfold FareyNeighbours
    rw [hright, hz]
    simp

private theorem farey_den_le_of_lt {a b c d : ℤ} (hb : 0 < b) (hd : 0 < d)
    (h : b * c - a * d = 1) {x : ℚ} (hx1 : (a : ℚ) / b < x) (hx2 : x < (c : ℚ) / d) :
    b + d ≤ (x.den : ℤ) ∧ ((x.den : ℤ) = b + d → x = ((a + c : ℚ)) / (b + d)) := by
  have hbq : (0 : ℚ) < (b : ℚ) := by exact_mod_cast hb
  have hdq : (0 : ℚ) < (d : ℚ) := by exact_mod_cast hd
  have hdenq : (0 : ℚ) < (x.den : ℚ) := by exact_mod_cast Rat.den_pos x
  rw [← Rat.num_div_den x] at hx1 hx2
  rw [div_lt_div_iff₀ hbq hdenq] at hx1
  rw [div_lt_div_iff₀ hdenq hdq] at hx2
  norm_cast at hx1 hx2
  -- Write `u` for `b * num − a * den` and `v` for `c * den − d * num`; both are positive.
  have hu : 1 ≤ b * x.num - a * (x.den : ℤ) := by nlinarith
  have hv : 1 ≤ c * (x.den : ℤ) - d * x.num := by nlinarith
  have hid : (x.den : ℤ) =
      d * (b * x.num - a * (x.den : ℤ)) + b * (c * (x.den : ℤ) - d * x.num) := by
    nlinarith [congrArg (fun z : ℤ => (x.den : ℤ) * z) h]
  refine ⟨by nlinarith, ?_⟩
  intro heq
  have hdu : 0 ≤ d * (b * x.num - a * (x.den : ℤ) - 1) :=
    mul_nonneg hd.le (sub_nonneg.mpr hu)
  have hbv : 0 ≤ b * (c * (x.den : ℤ) - d * x.num - 1) :=
    mul_nonneg hb.le (sub_nonneg.mpr hv)
  have e2 : d * (b * x.num - a * (x.den : ℤ) - 1) = 0 := by nlinarith
  have e3 : b * (c * (x.den : ℤ) - d * x.num - 1) = 0 := by nlinarith
  have hu1 : b * x.num - a * (x.den : ℤ) = 1 := by
    rcases mul_eq_zero.mp e2 with h0 | h1
    · omega
    · omega
  have hv1 : c * (x.den : ℤ) - d * x.num = 1 := by
    rcases mul_eq_zero.mp e3 with h0 | h1
    · omega
    · omega
  have hnum : x.num =
      c * (b * x.num - a * (x.den : ℤ)) + a * (c * (x.den : ℤ) - d * x.num) := by
    have h' : b * c - a * d - 1 = 0 := sub_eq_zero.mpr h
    linear_combination -(x.num * h')
  rw [hu1, hv1, mul_one, mul_one] at hnum
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (m : ℤ) = b + d :=
    ⟨(b + d).toNat, Int.toNat_of_nonneg (by omega)⟩
  have hdm : (x.den : ℤ) = (m : ℤ) := by omega
  have hdn : x.den = m := by exact_mod_cast hdm
  have hmcast : ((b + d : ℤ) : ℚ) = ((m : ℤ) : ℚ) := by exact_mod_cast hm.symm
  rw [← Rat.num_div_den x, hdn, show (x.num : ℚ) = ((a + c : ℤ) : ℚ) by rw [hnum, add_comm],
    ← Int.cast_natCast m, ← hmcast]
  norm_num [Int.cast_add]

/-- **THEOREM**. Two Farey neighbours with positive denominators `b` and `d` leave no fraction of
small denominator between them: every fraction strictly between has denominator at least `b + d`,
and the only one with denominator exactly `b + d` is their mediant. -/
theorem farey_den_le {a b c d : ℤ} (hb : 0 < b) (hd : 0 < d) (h : FareyNeighbours a b c d)
    {x : ℚ}
    (hx : ((a : ℚ) / b < x ∧ x < (c : ℚ) / d) ∨ ((c : ℚ) / d < x ∧ x < (a : ℚ) / b)) :
    b + d ≤ (x.den : ℤ) ∧ ((x.den : ℤ) = b + d → x = ((a + c : ℚ)) / (b + d)) := by
  rcases hx with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩
  · exact farey_den_le_of_lt hb hd (farey_det_eq hb hd h hx1 hx2) hx1 hx2
  · obtain ⟨h1, h2⟩ :=
      farey_den_le_of_lt hd hb (farey_det_eq hd hb h.symm hx1 hx2) hx1 hx2
    have hle : b + d ≤ (x.den : ℤ) := by omega
    refine ⟨hle, fun heq => ?_⟩
    have heq' : (x.den : ℤ) = d + b := by omega
    rw [h2 heq']
    ring

/-- **THEOREM**. Consecutive convergents are Farey neighbours: for `n ≥ 1` the cross determinant
of `fib (n + 1) / fib n` and `fib n / fib (n − 1)` is `1` or `−1`. -/
theorem golden_farey_neighbours (n : ℕ) (hn : 1 ≤ n) :
    FareyNeighbours (Nat.fib (n + 1) : ℤ) (Nat.fib n) (Nat.fib n) (Nat.fib (n - 1)) := by
  have h := cassini_pred n hn
  unfold FareyNeighbours
  rw [← pow_two, h]
  simp

private theorem fib_succ_eq (n : ℕ) (hn : 2 ≤ n) :
    Nat.fib (n - 1) + Nat.fib n = Nat.fib (n + 1) := by
  have h := Nat.fib_add_two (n := n - 1)
  rw [show n - 1 + 2 = n + 1 by omega, show n - 1 + 1 = n by omega] at h
  exact h.symm

/-- **THEOREM**. The next convergent is the mediant of the two before it:
`fib (n + 2) / fib (n + 1) = (fib n + fib (n + 1)) / (fib (n − 1) + fib n)`. -/
theorem golden_next_is_mediant (n : ℕ) (hn : 2 ≤ n) :
    goldenConvergent (n + 1) =
      ((Nat.fib n + Nat.fib (n + 1) : ℕ) : ℝ) / ((Nat.fib (n - 1) + Nat.fib n : ℕ) : ℝ) := by
  have e1 : ((Nat.fib (n + 2) : ℕ) : ℝ) = ((Nat.fib n + Nat.fib (n + 1) : ℕ) : ℝ) := by
    rw [Nat.cast_add]
    exact_mod_cast Nat.fib_add_two
  have e2 : ((Nat.fib (n + 1) : ℕ) : ℝ) = ((Nat.fib (n - 1) + Nat.fib n : ℕ) : ℝ) := by
    rw [Nat.cast_add]
    exact_mod_cast (fib_succ_eq n hn).symm
  show ((Nat.fib (n + 2) : ℕ) : ℝ) / ((Nat.fib (n + 1) : ℕ) : ℝ) = _
  rw [e1, e2]

/-- **THEOREM**. Between two consecutive convergents the only fraction of least denominator is
the next convergent. Every other fraction strictly between them has a larger denominator. -/
theorem golden_den_le_between (n : ℕ) (hn : 2 ≤ n) {x : ℚ}
    (hx : (((Nat.fib n : ℤ) : ℚ) / ((Nat.fib (n - 1) : ℤ) : ℚ) < x ∧
        x < ((Nat.fib (n + 1) : ℤ) : ℚ) / ((Nat.fib n : ℤ) : ℚ)) ∨
      (((Nat.fib (n + 1) : ℤ) : ℚ) / ((Nat.fib n : ℤ) : ℚ) < x ∧
        x < ((Nat.fib n : ℤ) : ℚ) / ((Nat.fib (n - 1) : ℤ) : ℚ))) :
    ((Nat.fib (n - 1) + Nat.fib n : ℕ) : ℤ) ≤ (x.den : ℤ) ∧
      ((x.den : ℤ) = ((Nat.fib (n - 1) + Nat.fib n : ℕ) : ℤ) →
        x = ((Nat.fib (n + 2) : ℤ) : ℚ) / ((Nat.fib (n + 1) : ℤ) : ℚ)) := by
  have hpos : ∀ k : ℕ, 1 ≤ k → (0 : ℤ) < ((Nat.fib k : ℕ) : ℤ) := fun k hk =>
    by exact_mod_cast fib_pos_of_one_le hk
  have hneigh : FareyNeighbours ((Nat.fib n : ℕ) : ℤ) ((Nat.fib (n - 1) : ℕ) : ℤ)
      ((Nat.fib (n + 1) : ℕ) : ℤ) ((Nat.fib n : ℕ) : ℤ) :=
    (golden_farey_neighbours n (by omega)).symm
  obtain ⟨h1, h2⟩ := farey_den_le (hpos (n - 1) (by omega)) (hpos n (by omega)) hneigh hx
  have hsum : ((Nat.fib (n - 1) + Nat.fib n : ℕ) : ℤ) =
      ((Nat.fib (n - 1) : ℕ) : ℤ) + ((Nat.fib n : ℕ) : ℤ) := by
    push_cast
    ring
  have hle : ((Nat.fib (n - 1) + Nat.fib n : ℕ) : ℤ) ≤ (x.den : ℤ) := by omega
  refine ⟨hle, fun heq => ?_⟩
  have heq' : (x.den : ℤ) = ((Nat.fib (n - 1) : ℕ) : ℤ) + ((Nat.fib n : ℕ) : ℤ) := by omega
  rw [h2 heq']
  push_cast
  congr 1 <;> simp only [← Nat.cast_add, Nat.fib_add_two, fib_succ_eq n hn]

/-! ### The continued fraction of the golden ratio -/

private theorem floor_goldenRatio : (⌊φ⌋ : ℤ) = 1 :=
  Int.floor_eq_iff.2 ⟨by exact_mod_cast Real.one_lt_goldenRatio.le,
    by exact_mod_cast Real.goldenRatio_lt_two⟩

private theorem fract_goldenRatio : Int.fract φ = φ - 1 := by
  have h : φ - Int.fract φ = 1 := by
    rw [Int.self_sub_fract, floor_goldenRatio, Int.cast_one]
  linarith

private theorem inv_fract_goldenRatio : (Int.fract φ)⁻¹ = φ := by
  have hpos : (0 : ℝ) < φ - 1 := by linarith [Real.one_lt_goldenRatio]
  rw [fract_goldenRatio, inv_eq_one_div, div_eq_iff hpos.ne', mul_sub, goldenRatio_sq']
  ring

/-- **THEOREM**. Every partial quotient of the continued fraction of φ is one. -/
theorem goldenRatio_partialQuotients (n : ℕ) :
    (GenContFract.of φ).s.get? n = some ⟨1, 1⟩ := by
  induction n with
  | zero =>
    have hfr : Int.fract φ ≠ 0 := by
      rw [fract_goldenRatio]
      linarith [Real.one_lt_goldenRatio]
    change (GenContFract.of φ).s.head = _
    rw [GenContFract.of_s_head hfr, inv_fract_goldenRatio, floor_goldenRatio]
    rfl
  | succ n ih =>
    rw [GenContFract.of_s_succ φ n, inv_fract_goldenRatio]
    exact ih

/-- **THEOREM**. Numerator and denominator of the `n`th convergent of the continued fraction of
φ are `fib (n + 2)` and `fib (n + 1)`. -/
theorem goldenRatio_conts (n : ℕ) :
    (GenContFract.of φ).conts n = ⟨Nat.fib (n + 2), Nat.fib (n + 1)⟩ := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      rw [GenContFract.zeroth_cont_eq_h_one, GenContFract.of_h_eq_floor, floor_goldenRatio]
      rfl
    | 1 =>
      rw [GenContFract.first_cont_eq (goldenRatio_partialQuotients 0), GenContFract.of_h_eq_floor,
        floor_goldenRatio, Int.cast_one]
      norm_num [Nat.fib_add_two]
    | k + 2 =>
      rw [GenContFract.conts_recurrence (goldenRatio_partialQuotients (k + 1))
        (ih k (by omega)) (ih (k + 1) (by omega))]
      rw [show k + 1 + 1 = k + 2 by omega, show k + 2 + 1 = k + 3 by omega,
        show k + 1 + 2 = k + 3 by omega, show k + 2 + 2 = k + 4 by omega]
      have h5 : Nat.fib (k + 3) = Nat.fib (k + 1) + Nat.fib (k + 2) := Nat.fib_add_two
      have h6 : Nat.fib (k + 4) = Nat.fib (k + 2) + Nat.fib (k + 3) := Nat.fib_add_two
      simp only [one_mul, h5, h6, Nat.cast_add]
      congr 1 <;> ring

/-- **THEOREM**. The `n`th convergent of the continued fraction of φ is
`fib (n + 2) / fib (n + 1)`. -/
theorem goldenRatio_convs (n : ℕ) :
    (GenContFract.of φ).convs n = goldenConvergent (n + 1) := by
  show (GenContFract.of φ).nums n / (GenContFract.of φ).dens n = _
  rw [GenContFract.num_eq_conts_a, GenContFract.den_eq_conts_b, goldenRatio_conts]
  rfl

/-- **THEOREM**. The denominators of the convergents of the continued fraction of φ are the
Fibonacci numbers. -/
theorem goldenRatio_dens (n : ℕ) : (GenContFract.of φ).dens n = Nat.fib (n + 1) := by
  rw [GenContFract.den_eq_conts_b, goldenRatio_conts]

/-- **THEOREM**. φ is the extreme case. While a continued fraction has not terminated, the
denominator of its `n`th convergent is at least `fib (n + 1)`. -/
theorem dens_ge_fib (v : ℝ) (n : ℕ) (h : n = 0 ∨ ¬ (GenContFract.of v).TerminatedAt (n - 1)) :
    (Nat.fib (n + 1) : ℝ) ≤ (GenContFract.of v).dens n :=
  GenContFract.succ_nth_fib_le_of_nth_den (v := v) h

private theorem goldenRatio_not_terminatedAt (n : ℕ) :
    ¬ (GenContFract.of φ).TerminatedAt n := by
  rw [GenContFract.terminatedAt_iff_s_none, goldenRatio_partialQuotients]
  exact fun h => absurd h (by simp)

/-- **THEOREM**. The error of a golden convergent is at most the reciprocal of the product of its
denominator and the next one. -/
theorem goldenConvergent_error_le (n : ℕ) (hn : 1 ≤ n) :
    |φ - goldenConvergent n| ≤ 1 / ((Nat.fib n : ℝ) * Nat.fib (n + 1)) := by
  have h := GenContFract.abs_sub_convs_le (K := ℝ) (v := φ) (n := n - 1)
    (goldenRatio_not_terminatedAt (n - 1))
  rw [goldenRatio_convs (n - 1), goldenRatio_dens (n - 1), goldenRatio_dens (n - 1 + 1)] at h
  rwa [Nat.sub_add_cancel hn] at h

/-- **THEOREM**. The golden convergents stay within the factor `1 + √5` of the lower bound: with
denominator `q = fib n` their error lies between `1 / ((1 + √5) q²)` and `1 / q²`. -/
theorem goldenConvergent_error_bounds (n : ℕ) (hn : 1 ≤ n) :
    1 / ((1 + √5) * (Nat.fib n : ℝ) ^ 2) ≤ |φ - goldenConvergent n| ∧
      |φ - goldenConvergent n| ≤ 1 / (Nat.fib n : ℝ) ^ 2 := by
  have hpos : 0 < (Nat.fib n : ℝ) := by exact_mod_cast fib_pos_of_one_le hn
  have hle : (Nat.fib n : ℝ) ≤ (Nat.fib (n + 1) : ℝ) := by
    exact_mod_cast Nat.fib_le_fib_succ (n := n)
  have hsq : (Nat.fib n : ℝ) ^ 2 ≤ (Nat.fib n : ℝ) * Nat.fib (n + 1) := by
    nlinarith [sq_nonneg (Nat.fib n : ℝ)]
  refine ⟨?_, ?_⟩
  · have hpz : (0 : ℤ) < (Nat.fib n : ℤ) := by exact_mod_cast fib_pos_of_one_le hn
    exact goldenRatio_badly_approximable ((Nat.fib (n + 1) : ℕ) : ℤ) ((Nat.fib n : ℕ) : ℤ)
      (by omega)
  · exact (goldenConvergent_error_le n hn).trans
      (one_div_le_one_div_of_le (sq_pos_of_pos hpos) hsq)

end

end Unification.FareyLocks
