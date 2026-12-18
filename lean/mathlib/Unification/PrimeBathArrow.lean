import Unification.TimeKronecker
import Unification.CombinationTones
import Unification.AlignmentRare
import Unification.ReversibleSurvival
import Unification.TimeFromReversibleWhole
import Unification.Vendor.PaperLib.Analysis.Fourier.BohrAlmostPeriodic
import Mathlib.NumberTheory.Bertrand

/-!
# Prime-bath arrow: finite recurrence, diverging wait, and infinite-mode energy drop

**THESIS.** Energy exchanged at near-alignments of prime-rooted oscillators is reversible in the
whole but irreversible as seen from any finite cut, because with infinitely many incommensurate
modes it never returns.

## Model

The whole state is a complex amplitude family `c : Nat.Primes → ℂ` evolving unitarily at the
prime-logarithm frequencies:

    ψ_p(t) = c_p · e^{i t log p}      (p prime).

The whole energy `∑'_p |ψ_p(t)|² = ∑'_p |c_p|²` is conserved identically at every time `t`.
Projecting onto the rank-one cut spanned by the initial state `ψ(0)` gives the survival amplitude
(cut autocorrelation `⟨ψ(0), ψ(t)⟩`):

    a_s(t) = ∑_{p ∈ s} |c_p|² e^{i t log p}     (finite prime set `s`),
    a(t)   = ∑'_p |c_p|² e^{i t log p}          (all primes, `Summable (fun p => ‖c p‖²)`),

with cut survival energy `|a(t)|²`. When `∑ |c_p|² = 1`, the cut starts at `a(0) = 1`,
`|a(0)|² = 1`.

## What is proved

1. **Finite recurrence** (`finiteCutAmp_returns_relatively_dense`, `finiteCutAmp_recurrence`,
   `finiteTorus_poincare_recurrence`, `finiteCutAmp_isBohrAlmostPeriodic`):
   - For every finite prime set `s`, any amplitude family `c`, and every `ε > 0`, both
     `finiteCutAmp s c t` and `‖finiteCutAmp s c t‖²` return within `ε` of their `t = 0` values
     inside every interval `(a, a + L]` for some `L > 0` (and hence at arbitrarily large times
     `t > T₀`), via `Unification.TimeKronecker.visits_relatively_dense`.
   - Measure-theoretic Poincaré recurrence on `(Torus s, torusMeasure s)` for every discrete time
     step `τ` follows directly from `Unification.ReversibleSurvival.recurrence`.

2. **Growing wait and no exact return** (`equalCutAmp_eq_one_iff`, `equalCutAmp_norm_eq_one_iff`,
   `equalCutAmp_wait_lower_bound`, `equalCutAmp_no_uniform_wait_bound`,
   `phaseBox_wait_lower_bound`, `torus_early_alignment_measure_tendsto_zero`):
   - For equal weights over `primeFinset P` (all primes `p ≤ P`), exact return `a_P(t) = 1`
     occurs only at `t = 0` once `2 ≤ π(P)`, and exact energy return `|a_P(t)| = 1` occurs only
     at `t = 0` once `3 ≤ π(P)` (by rational independence of prime logarithms).
   - For fixed `0 < ε < 1`, any uniform wait bound `L > 0` guaranteeing an `(ε/2)`-return of
     `equalCutAmp P` in every interval `(a, a + L]` satisfies the explicit lower bound
     `(ε / (4 log P)) · exp((1 - ε)² π(P)) ≤ L` once `2 exp(-(1 - ε)² π(P)) < 1/2`, which tends
     to `+∞` as `P → ∞` (using `AlignmentRare.alignment_fraction_le` and Bertrand's postulate
     `log P ≤ (π(P) + 1) log 2`). No uniform wait bound exists in `P`.
   - The analogous torus-volume lower bound holds for simultaneous phase visits
     `TimeKronecker.visits 0 (δ/2)` (`0 < δ < π`): `(δ / (3 log P)) · (π / δ)^{π(P)} ≤ L → +∞`.
   - For any fixed horizon `T > 0` and `0 < δ < π`, the Haar measure of initial phase vectors on
     the `π(P)`-torus that reach `ball 0 (δ/2)` within `[0, T]` is at most
     `(⌈T log P / δ⌉₊ + 1) · (δ / π)^{π(P)} → 0` as `P → ∞`.
   - **Scope note:** the diverging wait bounds govern the uniform recurrence wait (worst-case
     first return across starting times `a`), typical initial torus phases, and exact returns
     from `t = 0`. A lower bound on the specific `t = 0` first `ε`-return time after leaving `1`
     for fixed `t₀ > 0` is not proved here, as ruling out simultaneous alignment of all primes at
     an arbitrary fixed `t* > 0` requires primes in arbitrarily short relative intervals `(x, c x]`.

3. **Infinite limit — Wiener/Parseval Cesàro mean** (`finite_cesaro_parseval`,
   `tsum_cesaro_parseval`, `infCutAmp_cesaro_mean`, `tsum_norm_pow_four_lt_one`):
   - For any absolutely summable `w : Nat.Primes → ℂ`, the Cesàro mean of
     `|∑'_p w_p e^{i t log p}|²` converges to `∑'_p |w_p|²` (proved from orthogonality of
     `e^{i (log p - log q) t}` using `TimeLineHull.tendsto_timeAvg_exp` and `log p ≠ log q`,
     extended to infinite sums by uniform `ε/3` approximation).
   - Specializing to `w_p = |c_p|²` for square-summable `c` gives
     `timeAvg (fun t => ‖infCutAmp c t‖²) T → ∑'_p |c_p|⁴`.
   - When `∑'_p |c_p|² = 1` and no single mode dominates (`∀ p, ‖c p‖² < 1`), this Cesàro limit
     is strictly less than `1`: the cut retains on average only the diagonal part `∑'_p |c_p|⁴`,
     while `1 - ∑'_p |c_p|⁴ > 0` resides in the off-diagonal phases invisible to the cut.
   - Note that for any *fixed* square-summable `c`, `infCutAmp c` is still Bohr almost periodic
     (`infCutAmp_isBohrAlmostPeriodic`, via uniform convergence from finite sums); the
     disappearance of returns occurs along sequences whose mode weights spread out
     (`sup_p |c_p|² → 0`), as in the equal-weight family `equalCutAmp P` where the Cesàro mean
     `1 / π(P)` tends to `0`.

4. **Conservation** (`wholeState_reversible`, `wholeState_finite_energy_conserved`,
   `wholeState_energy_conserved`, `whole_conserved_cut_drops`):
   - The whole evolution is a reversible group action preserving `∑'_p |ψ_p(t)|² = 1` at every
     time `t`, contrasted explicitly with the cut's Cesàro drop to `∑'_p |c_p|⁴ < 1`.

5. **Connection to `TimeFromReversibleWhole.arrow_at_the_cut` and `StosszahlFromErasure`**:
   - Sampling the reversible prime-torus flow at one cycle of prime `2` (`τ₂ = 2π / log 2`)
     gives a concrete `TimeFromReversibleWhole.ReversibleWhole PrimeTorus` (`primeBathWhole`).
     Because `log 3 / log 2` is irrational (from `TimeLineHull.primeCombination_ne_zero`), the
     binary alignment detector `primeAlignmentCut` on prime `3` realizes at least `t` distinct
     length-`t` histories, discharging `RichHistory` (`primeAlignmentCut_richHistory`) and
     wiring directly into `TimeFromReversibleWhole.forced_erasure` (`primeBath_forced_erasure`)
     and `TimeFromReversibleWhole.arrow_at_the_cut` (`primeBath_arrow_at_the_cut`).
   - `Unification.StosszahlFromErasure` operates on a finite two-component product `[Fintype A]
     [Fintype B]`, so its finite-entropy theorems do not directly type-match the infinite compact
     product `PrimeTorus`. In that finite setting, `StosszahlFromErasure` proves that each tick
     of marginal projection discards mutual information `I(A; B)`; the prime bath provides the
     continuous-time, infinite-mode spectral counterpart showing why discarded off-diagonal
     correlations average to zero (`∑ |c_p|⁴ < 1`) and wait times diverge as bath size grows.

6. **Time symmetry of the cut leak** (`infCutAmp_neg`, `infCutAmp_survival_energy_even`,
   `infCutAmp_neg_interval_cesaro_eq`, `infCutAmp_cesaro_mean_neg_interval`,
   `whole_conserved_cut_drops_bidirectional`):
   - The infinite-bath survival amplitude at `-t` is the complex conjugate of the amplitude at `t`
     (real weights `|c_p|²`), hence `|a(-t)|² = |a(t)|²` and Cesàro means over `[-T,0]` and
     `[0,T]` coincide; the Cesàro drop below `1` holds in both time directions.
   - **THESIS:** the leak alone picks no direction.

7. **Record anchoring** (`WrittenCellAt`, `primeBath_record_anchoring_corollary`):
   - A completed write in `bridge.run t₀` (`SteadyRegistrar.writes > 0`) anchors cut time at step
     `t₀`: elapsed cut time is monotone in steps after registration and grows unboundedly, while
     the prime-bath leak remains symmetric in continuous time; forced erasure forbids recovering
     the record backward even though the whole evolution is two-sided.
   - **THESIS:** the direction is set by the record, not by the bath.
-/

namespace Unification.PrimeBathArrow

open Unification.TimeLineHull Unification.TimeInfiniteD Unification.TimeKronecker
open Unification.AlignmentRare Unification.ReversibleSurvival Unification.TimeFromReversibleWhole
open Filter MeasureTheory Set Metric
open scoped BigOperators Topology

noncomputable section

local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-! ## Core definitions: prime-rooted oscillators, whole state, and cut amplitude -/

/-- Unit-modulus prime-rooted oscillator mode `e^{i (log p) t}` at prime `p` and real time `t`. -/
def primeMode (p : Nat.Primes) (t : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((Real.log (p.val : ℝ) * t : ℝ) : ℂ))

/-- Finite set of all primes up to `P`, viewed as elements of `Nat.Primes`. -/
def primeFinset (P : ℕ) : Finset Nat.Primes :=
  (primeClocks P).subtype Nat.Prime

/-- Whole oscillator state at time `t`: each mode `p` evolves unitarily at frequency `log p`. -/
def wholeState (c : Nat.Primes → ℂ) (t : ℝ) (p : Nat.Primes) : ℂ :=
  c p * primeMode p t

/-- Cut survival amplitude `a_s(t) = ∑_{p ∈ s} |c_p|² e^{i t log p}` on a finite prime set `s`. -/
def finiteCutAmp (s : Finset Nat.Primes) (c : Nat.Primes → ℂ) (t : ℝ) : ℂ :=
  ∑ p ∈ s, ((‖c p‖ ^ 2 : ℝ) : ℂ) * primeMode p t

/-- Infinite-bath cut survival amplitude `a(t) = ∑'_p |c_p|² e^{i t log p}` over all primes. -/
def infCutAmp (c : Nat.Primes → ℂ) (t : ℝ) : ℂ :=
  ∑' p : Nat.Primes, ((‖c p‖ ^ 2 : ℝ) : ℂ) * primeMode p t

/-- Normalized equal-weight amplitudes supported on a finite prime set `s`:
`|c_p|² = 1 / s.card` for `p ∈ s`, `0` otherwise. -/
def equalWeights (s : Finset Nat.Primes) (p : Nat.Primes) : ℂ :=
  if p ∈ s then ((1 / Real.sqrt (s.card : ℝ) : ℝ) : ℂ) else 0

/-- Equal-weight cut survival amplitude over all primes `p ≤ P`. -/
def equalCutAmp (P : ℕ) (t : ℝ) : ℂ :=
  finiteCutAmp (primeFinset P) (equalWeights (primeFinset P)) t

/-! ## Basic algebraic and analytic identities -/

lemma primeMode_zero (p : Nat.Primes) : primeMode p 0 = 1 := by
  simp [primeMode]

lemma norm_primeMode (p : Nat.Primes) (t : ℝ) : ‖primeMode p t‖ = 1 := by
  unfold primeMode
  rw [Complex.norm_exp]
  have hre : (Complex.I * ((Real.log (p.val : ℝ) * t : ℝ) : ℂ)).re = 0 := by
    simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im,
      zero_mul, mul_zero, sub_zero]
  rw [hre, Real.exp_zero]

lemma primeMode_add (p : Nat.Primes) (t u : ℝ) :
    primeMode p (t + u) = primeMode p t * primeMode p u := by
  unfold primeMode
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma star_primeMode (p : Nat.Primes) (t : ℝ) :
    star (primeMode p t) = Complex.exp (Complex.I * ((-Real.log (p.val : ℝ) * t : ℝ) : ℂ)) := by
  unfold primeMode
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
  push_cast
  ring

lemma primeMode_mul_star (p q : Nat.Primes) (t : ℝ) :
    primeMode p t * star (primeMode q t) =
      Complex.exp (Complex.I * (((Real.log (p.val : ℝ) - Real.log (q.val : ℝ)) * t : ℝ) : ℂ)) := by
  rw [star_primeMode, primeMode, ← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma primeMode_eq_toCircle (p : Nat.Primes) (t : ℝ) :
    primeMode p t = ((AddCircle.toCircle (primeFlow t p) : Circle) : ℂ) := by
  unfold primeMode primeFlow
  rw [AddCircle.toCircle_apply_mk, Circle.coe_exp, div_self Real.two_pi_pos.ne', one_mul]
  congr 1
  push_cast
  ring

lemma continuous_primeMode (p : Nat.Primes) : Continuous (primeMode p) := by
  unfold primeMode
  fun_prop

lemma prime_log_pos (p : Nat.Primes) : 0 < Real.log (p.val : ℝ) :=
  Real.log_pos (by exact_mod_cast p.property.one_lt)

lemma prime_log_inj {p q : Nat.Primes} (h : Real.log (p.val : ℝ) = Real.log (q.val : ℝ)) :
    p = q := by
  have hp : (0 : ℝ) < (p.val : ℝ) := by exact_mod_cast p.property.pos
  have hq : (0 : ℝ) < (q.val : ℝ) := by exact_mod_cast q.property.pos
  have heq : (p.val : ℝ) = (q.val : ℝ) := Real.log_injOn_pos hp hq h
  exact Subtype.ext (by exact_mod_cast heq)

lemma mem_primeFinset_iff {P : ℕ} {p : Nat.Primes} :
    p ∈ primeFinset P ↔ p.val ≤ P := by
  exact (Finset.mem_subtype (s := primeClocks P) (p := Nat.Prime)).trans
    (by simp [primeClocks, p.property])

lemma card_primeFinset (P : ℕ) : (primeFinset P).card = Nat.primeCounting P := by
  rw [primeFinset, ← primeClocks_card]
  refine Finset.card_bij (fun p _ => p.val) (fun p hp => (Finset.mem_subtype.mp hp))
    (fun p₁ _ p₂ _ h => Subtype.ext h) (fun n hn => ?_)
  exact ⟨⟨n, primeClocks_prime P n hn⟩, Finset.mem_subtype.mpr hn, rfl⟩

lemma sum_primeFinset_eq_primeClocks {E : Type*} [AddCommMonoid E] (P : ℕ) (f : ℕ → E) :
    ∑ p ∈ primeFinset P, f p.val = ∑ p ∈ primeClocks P, f p := by
  refine Finset.sum_bij (fun p _ => p.val) (fun p hp => Finset.mem_subtype.mp hp)
    (fun p₁ _ p₂ _ h => Subtype.ext h) (fun n hn => ?_) (fun _ _ => rfl)
  exact ⟨⟨n, primeClocks_prime P n hn⟩, Finset.mem_subtype.mpr hn, rfl⟩

lemma equalWeights_norm_sq {s : Finset Nat.Primes} {p : Nat.Primes} (hp : p ∈ s) :
    ‖equalWeights s p‖ ^ 2 = (s.card : ℝ)⁻¹ := by
  simp only [equalWeights, hp, ite_true, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    one_div, inv_pow, Real.sq_sqrt (Nat.cast_nonneg s.card)]

lemma equalWeights_sum_sq {s : Finset Nat.Primes} (hs : s.Nonempty) :
    ∑ p ∈ s, ‖equalWeights s p‖ ^ 2 = 1 := by
  have hc : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.card_pos.ne'
  rw [Finset.sum_congr rfl fun p hp => equalWeights_norm_sq hp, Finset.sum_const, nsmul_eq_mul,
    mul_inv_cancel₀ hc]

lemma finiteCutAmp_zero (s : Finset Nat.Primes) (c : Nat.Primes → ℂ) :
    finiteCutAmp s c 0 = ((∑ p ∈ s, ‖c p‖ ^ 2 : ℝ) : ℂ) := by
  simp [finiteCutAmp, primeMode_zero]

lemma norm_finiteCutAmp_le (s : Finset Nat.Primes) (c : Nat.Primes → ℂ) (t : ℝ) :
    ‖finiteCutAmp s c t‖ ≤ ∑ p ∈ s, ‖c p‖ ^ 2 := by
  calc ‖finiteCutAmp s c t‖
      ≤ ∑ p ∈ s, ‖((‖c p‖ ^ 2 : ℝ) : ℂ) * primeMode p t‖ := norm_sum_le _ _
    _ = ∑ p ∈ s, ‖c p‖ ^ 2 := by
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [norm_mul, norm_primeMode, mul_one, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]

lemma equalCutAmp_zero {P : ℕ} (hP : 0 < Nat.primeCounting P) :
    equalCutAmp P 0 = 1 := by
  have hs : (primeFinset P).Nonempty := Finset.card_pos.mp (by rwa [card_primeFinset])
  rw [equalCutAmp, finiteCutAmp_zero, equalWeights_sum_sq hs, Complex.ofReal_one]

lemma equalCutAmp_re (P : ℕ) (t : ℝ) :
    (equalCutAmp P t).re = (Nat.primeCounting P : ℝ)⁻¹ * primeReading P t := by
  rw [equalCutAmp, finiteCutAmp, Complex.re_sum]
  have hterm : ∀ p ∈ primeFinset P,
      (((‖equalWeights (primeFinset P) p‖ ^ 2 : ℝ) : ℂ) * primeMode p t).re =
        (Nat.primeCounting P : ℝ)⁻¹ * Real.cos (t * Real.log (p.val : ℝ)) := by
    intro p hp
    rw [equalWeights_norm_sq hp, card_primeFinset, Complex.re_ofReal_mul, primeMode]
    have hre : (Complex.exp (Complex.I * ((Real.log (p.val : ℝ) * t : ℝ) : ℂ))).re =
        Real.cos (t * Real.log (p.val : ℝ)) := by
      rw [mul_comm Complex.I, Complex.exp_mul_I, Complex.add_re, Complex.cos_ofReal_re,
        Complex.mul_re, Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.I_re, Complex.I_im]
      simp [mul_comm]
    rw [hre]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
    sum_primeFinset_eq_primeClocks P (fun n => Real.cos (t * Real.log (n : ℝ)))]
  rfl

/-- Chord-vs-arc inequality: `‖e^{i θ} - 1‖ ≤ |θ|` for every real angle `θ`. -/
private lemma norm_exp_I_mul_sub_one_le (θ : ℝ) :
    ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ ≤ |θ| := by
  have hsq : ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ ^ 2 = (2 * Real.sin (θ / 2)) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, mul_comm Complex.I, Complex.exp_mul_I]
    simp only [Complex.sub_re, Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re,
      Complex.sin_ofReal_re, Complex.I_re, Complex.sin_ofReal_im, Complex.I_im,
      Complex.one_re, Complex.sub_im, Complex.add_im, Complex.cos_ofReal_im, Complex.mul_im,
      Complex.one_im]
    have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      have := Real.cos_two_mul' (θ / 2)
      rw [mul_div_cancel₀ _ (two_ne_zero)] at this
      have hsc := Real.sin_sq_add_cos_sq (θ / 2)
      linarith
    have hsc := Real.sin_sq_add_cos_sq θ
    nlinarith
  have h1 : ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ = |2 * Real.sin (θ / 2)| := by
    have h := congrArg Real.sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq_eq_abs] at h
  rw [h1, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
  calc 2 * |Real.sin (θ / 2)|
      ≤ 2 * |θ / 2| := mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (by positivity)
    _ = |θ| := by rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2), mul_div_cancel₀ _ two_ne_zero]

/-- On the circle of circumference `2π`, `‖e^{i t log p} - 1‖ ≤ dist (primeFlow t p) 0`. -/
lemma norm_primeMode_sub_one_le_dist (p : Nat.Primes) (t : ℝ) :
    ‖primeMode p t - 1‖ ≤ dist (primeFlow t p) 0 := by
  set x : ℝ := t * Real.log (p.val : ℝ)
  set k : ℤ := round ((2 * Real.pi)⁻¹ * x)
  set θ : ℝ := x - (k : ℝ) * (2 * Real.pi)
  have hdist : dist (primeFlow t p) 0 = |θ| := by
    rw [dist_zero_right, primeFlow]
    exact AddCircle.norm_eq (2 * Real.pi)
  have hexp : primeMode p t = Complex.exp (Complex.I * (θ : ℂ)) := by
    unfold primeMode
    have hsplit : Complex.I * ((Real.log (p.val : ℝ) * t : ℝ) : ℂ) =
        Complex.I * (θ : ℂ) + (k : ℂ) * (2 * Real.pi * Complex.I) := by
      simp only [θ, x]
      push_cast
      ring
    rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [hdist, hexp]
  exact norm_exp_I_mul_sub_one_le θ

/-! ## Part 1: Finite recurrence -/

/-- **THEOREM (Part 1, finite recurrence — relative density).**
For every finite prime set `s`, any amplitude family `c : Nat.Primes → ℂ`, and every `ε > 0`,
there exists a finite wait bound `L > 0` such that every interval `(a, a + L]` contains a time
`t` at which both the cut amplitude `finiteCutAmp s c t` and its survival energy
`‖finiteCutAmp s c t‖²` return within `ε` of their initial values at `t = 0`. -/
theorem finiteCutAmp_returns_relatively_dense (s : Finset Nat.Primes) (c : Nat.Primes → ℂ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ L > 0, ∀ a : ℝ, ∃ t ∈ Set.Ioc a (a + L),
      ‖finiteCutAmp s c t - finiteCutAmp s c 0‖ < ε ∧
        |‖finiteCutAmp s c t‖ ^ 2 - ‖finiteCutAmp s c 0‖ ^ 2| < ε := by
  set M : ℝ := ∑ p ∈ s, ‖c p‖ ^ 2 with hM_def
  have hM_nonneg : 0 ≤ M := Finset.sum_nonneg fun p _ => sq_nonneg _
  set δ : ℝ := ε / (2 * M ^ 2 + M + 1) with hδ_def
  have hdenom_pos : 0 < 2 * M ^ 2 + M + 1 := by positivity
  have hδ_pos : 0 < δ := div_pos hε hdenom_pos
  obtain ⟨L, hL, hvis⟩ := visits_relatively_dense (0 : Torus s) hδ_pos
  refine ⟨L, hL, fun a => ?_⟩
  obtain ⟨t, ht_mem, ht_vis⟩ := hvis a
  have hamp : ‖finiteCutAmp s c t - finiteCutAmp s c 0‖ ≤ M * δ := by
    have hsub : finiteCutAmp s c t - finiteCutAmp s c 0 =
        ∑ p ∈ s, ((‖c p‖ ^ 2 : ℝ) : ℂ) * (primeMode p t - 1) := by
      simp [finiteCutAmp, primeMode_zero, Finset.sum_sub_distrib, mul_sub]
    rw [hsub]
    calc ‖∑ p ∈ s, ((‖c p‖ ^ 2 : ℝ) : ℂ) * (primeMode p t - 1)‖
        ≤ ∑ p ∈ s, ‖((‖c p‖ ^ 2 : ℝ) : ℂ) * (primeMode p t - 1)‖ := norm_sum_le _ _
      _ ≤ ∑ p ∈ s, ‖c p‖ ^ 2 * δ := by
          refine Finset.sum_le_sum fun p hp => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          exact (norm_primeMode_sub_one_le_dist p t).trans (ht_vis ⟨p, hp⟩).le
      _ = M * δ := by rw [← Finset.sum_mul]
  have hamp_lt : ‖finiteCutAmp s c t - finiteCutAmp s c 0‖ < ε := by
    calc ‖finiteCutAmp s c t - finiteCutAmp s c 0‖
        ≤ M * δ := hamp
      _ = ε * (M / (2 * M ^ 2 + M + 1)) := by rw [hδ_def]; ring
      _ < ε * 1 := by
          refine mul_lt_mul_of_pos_left ?_ hε
          rw [div_lt_one hdenom_pos]
          nlinarith
      _ = ε := mul_one ε
  have hnorm0 : ‖finiteCutAmp s c 0‖ ≤ M := norm_finiteCutAmp_le s c 0
  have hnormt : ‖finiteCutAmp s c t‖ ≤ M := norm_finiteCutAmp_le s c t
  have hen_lt : |‖finiteCutAmp s c t‖ ^ 2 - ‖finiteCutAmp s c 0‖ ^ 2| < ε := by
    have hdiff : |‖finiteCutAmp s c t‖ - ‖finiteCutAmp s c 0‖| ≤
        ‖finiteCutAmp s c t - finiteCutAmp s c 0‖ := abs_norm_sub_norm_le _ _
    have hfac : |‖finiteCutAmp s c t‖ ^ 2 - ‖finiteCutAmp s c 0‖ ^ 2| =
        |‖finiteCutAmp s c t‖ - ‖finiteCutAmp s c 0‖| *
          (‖finiteCutAmp s c t‖ + ‖finiteCutAmp s c 0‖) := by
      rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)), mul_comm]
    rw [hfac]
    calc |‖finiteCutAmp s c t‖ - ‖finiteCutAmp s c 0‖| *
            (‖finiteCutAmp s c t‖ + ‖finiteCutAmp s c 0‖)
        ≤ (M * δ) * (2 * M) := by
          refine mul_le_mul (hdiff.trans hamp) (by linarith)
            (add_nonneg (norm_nonneg _) (norm_nonneg _)) (mul_nonneg hM_nonneg hδ_pos.le)
      _ = ε * ((2 * M ^ 2) / (2 * M ^ 2 + M + 1)) := by rw [hδ_def]; ring
      _ < ε * 1 := by
          refine mul_lt_mul_of_pos_left ?_ hε
          rw [div_lt_one hdenom_pos]
          nlinarith
      _ = ε := mul_one ε
  exact ⟨t, ht_mem, hamp_lt, hen_lt⟩

/-- **THEOREM (Part 1, finite recurrence — arbitrarily large times).**
For every finite prime set `s`, amplitude family `c`, tolerance `ε > 0`, and horizon `T₀ : ℝ`,
there exists a time `t > T₀` where both the cut amplitude and its survival energy return within
`ε` of their initial values. -/
theorem finiteCutAmp_recurrence (s : Finset Nat.Primes) (c : Nat.Primes → ℂ)
    {ε : ℝ} (hε : 0 < ε) (T₀ : ℝ) :
    ∃ t > T₀,
      ‖finiteCutAmp s c t - finiteCutAmp s c 0‖ < ε ∧
        |‖finiteCutAmp s c t‖ ^ 2 - ‖finiteCutAmp s c 0‖ ^ 2| < ε := by
  obtain ⟨L, _, hL⟩ := finiteCutAmp_returns_relatively_dense s c hε
  obtain ⟨t, ht_mem, hamp, hen⟩ := hL T₀
  exact ⟨t, ht_mem.1, hamp, hen⟩

/-- **THEOREM (Part 1, measure-theoretic Poincaré recurrence on the finite prime torus).**
For every finite prime set `s`, every discrete step `τ : ℝ`, and every measurable region
`U ⊆ Torus s`, Haar-almost every initial phase in `U` returns to `U` infinitely often under
the prime-torus translation `θ ↦ θ + primeFlow_s τ`. Reuses `ReversibleSurvival.recurrence`. -/
theorem finiteTorus_poincare_recurrence (s : Finset Nat.Primes) (τ : ℝ)
    {U : Set (Torus s)} (hU : MeasurableSet U) :
    ∀ᵐ θ ∂torusMeasure s, θ ∈ U →
      ∃ᶠ n in atTop, (fun x : Torus s => x + fun p : ↥s => primeFlow τ p)^[n] θ ∈ U := by
  have hmp : MeasurePreserving (fun x : Torus s => x + fun p : ↥s => primeFlow τ p)
      (torusMeasure s) (torusMeasure s) :=
    measurePreserving_add_right (torusMeasure s) (fun p : ↥s => primeFlow τ p)
  exact ReversibleSurvival.recurrence hmp hU

/-- Each prime oscillator mode `t ↦ e^{i (log p) t}` is Bohr almost periodic. -/
lemma primeMode_isBohrAlmostPeriodic (p : Nat.Primes) :
    Fourier.IsBohrAlmostPeriodic (primeMode p) := by
  have h := Fourier.isBohrAlmostPeriodic_cexp_inner (E := ℝ) (Real.log (p.val : ℝ) / (2 * Real.pi))
  refine h.congr fun t => ?_
  unfold primeMode
  congr 1
  simp only [RCLike.inner_apply, conj_trivial]
  have h2pi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  push_cast
  field_simp [h2pi]

/-- Every finite-cut survival amplitude `finiteCutAmp s c` is Bohr almost periodic. -/
theorem finiteCutAmp_isBohrAlmostPeriodic (s : Finset Nat.Primes) (c : Nat.Primes → ℂ) :
    Fourier.IsBohrAlmostPeriodic (finiteCutAmp s c) :=
  Fourier.IsBohrAlmostPeriodic.finset_sum s fun p _ =>
    (primeMode_isBohrAlmostPeriodic p).smul (((‖c p‖ ^ 2 : ℝ) : ℂ))

/-- For any fixed square-summable family `c`, the infinite-bath survival amplitude `infCutAmp c`
is Bohr almost periodic (as a uniform limit of finite-cut amplitudes). -/
theorem infCutAmp_isBohrAlmostPeriodic {c : Nat.Primes → ℂ}
    (hc : Summable (fun p : Nat.Primes => ‖c p‖ ^ 2)) :
    Fourier.IsBohrAlmostPeriodic (infCutAmp c) :=
  Fourier.IsBohrAlmostPeriodic.tsum_of_summable_norm
    (fun p => (primeMode_isBohrAlmostPeriodic p).smul (((‖c p‖ ^ 2 : ℝ) : ℂ)))
    hc
    (fun p t => by
      rw [norm_mul, norm_primeMode, mul_one, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)])

/-! ## Part 2: Growing wait and no exact return -/

/-- If `e^{i θ} = 1` for real `θ`, then `θ` is an integer multiple of `2π`. -/
private lemma exists_int_mul_two_pi_of_exp_eq_one {θ : ℝ}
    (h : Complex.exp (Complex.I * (θ : ℂ)) = 1) : ∃ m : ℤ, θ = (m : ℝ) * (2 * Real.pi) := by
  rw [mul_comm Complex.I, Complex.exp_eq_one_iff] at h
  obtain ⟨m, hm⟩ := h
  refine ⟨m, ?_⟩
  have hdiv : (θ : ℂ) = (m : ℂ) * (2 * Real.pi : ℂ) := by
    apply mul_right_cancel₀ Complex.I_ne_zero
    simpa [mul_assoc] using hm
  exact_mod_cast hdiv

/-- Two distinct primes `p ≠ q` cannot simultaneously have `primeMode p t = 1` and
`primeMode q t = 1` at any nonzero time `t`. -/
private lemma primeMode_pair_eq_one_imp_zero {p q : Nat.Primes} (hpq : p ≠ q) {t : ℝ}
    (hp : primeMode p t = 1) (hq : primeMode q t = 1) : t = 0 := by
  by_contra ht
  obtain ⟨m, hm⟩ := exists_int_mul_two_pi_of_exp_eq_one hp
  obtain ⟨n, hn⟩ := exists_int_mul_two_pi_of_exp_eq_one hq
  have hm_ne : m ≠ 0 := by
    intro hm0
    rw [hm0, Int.cast_zero, zero_mul] at hm
    exact mul_ne_zero (prime_log_pos p).ne' ht hm
  let f : Fin 2 → ℕ := ![p.val, q.val]
  let k : Fin 2 → ℤ := ![n, -m]
  have hf_inj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [f]
    · exact (hpq (Subtype.ext hij)).elim
    · exact (hpq (Subtype.ext hij.symm)).elim
  have hf_prime : ∀ i ∈ (Finset.univ : Finset (Fin 2)), (f i).Prime := by
    intro i _
    fin_cases i
    · exact p.property
    · exact q.property
  have hcomb : ∑ i ∈ (Finset.univ : Finset (Fin 2)), (k i : ℝ) * Real.log (f i : ℝ) = 0 := by
    simp only [Fin.sum_univ_two, f, k, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_neg]
    have h1 : (n : ℝ) * (Real.log (p.val : ℝ) * t) = (m : ℝ) * (Real.log (q.val : ℝ) * t) := by
      rw [hm, hn]; ring
    have h2 : ((n : ℝ) * Real.log (p.val : ℝ) + -(m : ℝ) * Real.log (q.val : ℝ)) * t = 0 := by
      linarith
    exact (mul_eq_zero.mp h2).resolve_right ht
  exact primeCombination_ne_zero f hf_inj Finset.univ hf_prime k
    ⟨1, Finset.mem_univ 1, by simp [k, hm_ne]⟩ hcomb

/-- **THEOREM (Part 2, no exact amplitude return for `π(P) ≥ 2`).**
With at least two prime oscillators (`2 ≤ π(P)`), the equal-weight cut amplitude equals `1`
if and only if `t = 0`. -/
theorem equalCutAmp_eq_one_iff {P : ℕ} (hP : 2 ≤ Nat.primeCounting P) (t : ℝ) :
    equalCutAmp P t = 1 ↔ t = 0 := by
  constructor
  · intro h
    have hcard : 2 ≤ (primeFinset P).card := by rwa [card_primeFinset]
    have hre : (equalCutAmp P t).re = 1 := by rw [h]; simp
    rw [equalCutAmp_re, inv_mul_eq_one₀ (by positivity)] at hre
    have hall : ∀ p ∈ primeFinset P, Real.cos (t * Real.log (p.val : ℝ)) = 1 := by
      have hsum : ∑ p ∈ primeFinset P, (1 - Real.cos (t * Real.log (p.val : ℝ))) = 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, card_primeFinset,
          sum_primeFinset_eq_primeClocks P (fun n => Real.cos (t * Real.log (n : ℝ)))]
        change (Nat.primeCounting P : ℝ) - primeReading P t = 0
        linarith
      intro p hp
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun q _ => by linarith [Real.cos_le_one (t * Real.log (q.val : ℝ))])).mp hsum p hp
      linarith
    have hmode_one : ∀ p ∈ primeFinset P, primeMode p t = 1 := by
      intro p hp
      have hc1 := hall p hp
      have hs0 : Real.sin (t * Real.log (p.val : ℝ)) = 0 := by
        have hsc := Real.sin_sq_add_cos_sq (t * Real.log (p.val : ℝ))
        nlinarith
      unfold primeMode
      rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        mul_comm (Real.log (p.val : ℝ)) t, hc1, hs0]
      simp
    obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp (by omega : 1 < (primeFinset P).card)
    exact primeMode_pair_eq_one_imp_zero hpq (hmode_one p hp) (hmode_one q hq)
  · rintro rfl
    exact equalCutAmp_zero (by omega)

/-- **THEOREM (Part 2, no exact energy return for `π(P) ≥ 3`).**
With at least three prime oscillators (`3 ≤ π(P)`), the equal-weight cut survival norm equals `1`
if and only if `t = 0`. -/
theorem equalCutAmp_norm_eq_one_iff {P : ℕ} (hP : 3 ≤ Nat.primeCounting P) (t : ℝ) :
    ‖equalCutAmp P t‖ = 1 ↔ t = 0 := by
  constructor
  · intro h
    by_contra ht
    have hcard : 3 ≤ (primeFinset P).card := by rwa [card_primeFinset]
    have hpos : (0 : ℝ) < (primeFinset P).card := by exact_mod_cast (by omega : 0 < (primeFinset P).card)
    set u : ℂ := equalCutAmp P t with hu_def
    have hu_norm : ‖u‖ = 1 := h
    have hsu_re : (star u * u).re = 1 := by
      rw [Complex.star_def, Complex.conj_mul', hu_norm]
      norm_num
    have hsum_re : ∑ p ∈ primeFinset P, (star u * primeMode p t).re = (primeFinset P).card := by
      have hmul : star u * u =
          ((primeFinset P).card : ℂ)⁻¹ * ∑ p ∈ primeFinset P, star u * primeMode p t := by
        rw [Finset.mul_sum, hu_def, equalCutAmp, finiteCutAmp, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [equalWeights_norm_sq hp]
        push_cast
        ring
      have hre := congrArg Complex.re hmul
      rw [hsu_re, show (((primeFinset P).card : ℂ)⁻¹ * ∑ p ∈ primeFinset P, star u * primeMode p t).re =
          ((primeFinset P).card : ℝ)⁻¹ * ∑ p ∈ primeFinset P, (star u * primeMode p t).re by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.re_ofReal_mul, Complex.re_sum]] at hre
      exact ((inv_mul_eq_one₀ hpos.ne').mp hre.symm).symm
    have hle_one : ∀ p : Nat.Primes, (star u * primeMode p t).re ≤ 1 := fun p => by
      calc (star u * primeMode p t).re
          ≤ ‖star u * primeMode p t‖ := Complex.re_le_norm _
        _ = 1 := by rw [norm_mul, norm_star, hu_norm, norm_primeMode, mul_one]
    have hall_eq : ∀ p ∈ primeFinset P, primeMode p t = u := by
      have hzero : ∑ p ∈ primeFinset P, (1 - (star u * primeMode p t).re) = 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hsum_re, sub_self]
      intro p hp
      have hre1 : (star u * primeMode p t).re = 1 := by
        have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun q _ => sub_nonneg.mpr (hle_one q))).mp hzero p hp
        linarith
      have hnorm1 : ‖star u * primeMode p t‖ = 1 := by
        rw [norm_mul, norm_star, hu_norm, norm_primeMode, mul_one]
      have him0 : (star u * primeMode p t).im = 0 := by
        have hsq : (star u * primeMode p t).re ^ 2 + (star u * primeMode p t).im ^ 2 = 1 := by
          have := Complex.sq_norm (star u * primeMode p t)
          rw [hnorm1, one_pow, Complex.normSq_apply] at this
          nlinarith
        nlinarith
      have h1 : star u * primeMode p t = 1 := Complex.ext (by simpa using hre1) (by simpa using him0)
      have huu : u * star u = 1 := by
        rw [Complex.star_def, Complex.mul_conj', hu_norm]
        norm_num
      calc primeMode p t = (u * star u) * primeMode p t := by rw [huu, one_mul]
        _ = u * (star u * primeMode p t) := mul_assoc _ _ _
        _ = u := by rw [h1, mul_one]
    -- Pick three distinct primes `p, q, r ∈ primeFinset P`.
    obtain ⟨p, hp⟩ := Finset.card_pos.mp (by omega : 0 < (primeFinset P).card)
    obtain ⟨q, hq_er⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hp]; omega : 0 < ((primeFinset P).erase p).card)
    have hq := Finset.mem_of_mem_erase hq_er
    have hqp : q ≠ p := Finset.ne_of_mem_erase hq_er
    obtain ⟨r, hr_er⟩ := Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem hq_er, Finset.card_erase_of_mem hp]; omega :
      0 < (((primeFinset P).erase p).erase q).card)
    have hr_er' := Finset.mem_of_mem_erase hr_er
    have hr := Finset.mem_of_mem_erase hr_er'
    have hrq : r ≠ q := Finset.ne_of_mem_erase hr_er
    have hrp : r ≠ p := Finset.ne_of_mem_erase hr_er'
    -- `primeMode q t * star (primeMode p t) = 1` and `primeMode r t * star (primeMode p t) = 1`.
    have huu : u * star u = 1 := by
      rw [Complex.star_def, Complex.mul_conj', hu_norm]
      norm_num
    have hqp1 : primeMode q t * star (primeMode p t) = 1 := by
      rw [hall_eq q hq, hall_eq p hp, huu]
    have hrp1 : primeMode r t * star (primeMode p t) = 1 := by
      rw [hall_eq r hr, hall_eq p hp, huu]
    rw [primeMode_mul_star] at hqp1 hrp1
    obtain ⟨m, hm⟩ := exists_int_mul_two_pi_of_exp_eq_one hqp1
    obtain ⟨n, hn⟩ := exists_int_mul_two_pi_of_exp_eq_one hrp1
    have hm_ne : m ≠ 0 := by
      intro hm0
      rw [hm0, Int.cast_zero, zero_mul] at hm
      have hlog : Real.log (q.val : ℝ) = Real.log (p.val : ℝ) :=
        sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_right ht)
      exact hqp (prime_log_inj hlog)
    let f : Fin 3 → ℕ := ![p.val, q.val, r.val]
    let k : Fin 3 → ℤ := ![m - n, n, -m]
    have hf_inj : Function.Injective f := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢
      all_goals first
        | exact absurd (Subtype.ext hij) hqp
        | exact absurd (Subtype.ext hij.symm) hqp
        | exact absurd (Subtype.ext hij) hrp
        | exact absurd (Subtype.ext hij.symm) hrp
        | exact absurd (Subtype.ext hij) hrq
        | exact absurd (Subtype.ext hij.symm) hrq
    have hf_prime : ∀ i ∈ (Finset.univ : Finset (Fin 3)), (f i).Prime := by
      intro i _
      fin_cases i
      · exact p.property
      · exact q.property
      · exact r.property
    have hcomb : ∑ i ∈ (Finset.univ : Finset (Fin 3)), (k i : ℝ) * Real.log (f i : ℝ) = 0 := by
      simp only [Fin.sum_univ_three, f, k, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Int.cast_sub]
      have h1 : (n : ℝ) * ((Real.log (q.val : ℝ) - Real.log (p.val : ℝ)) * t) =
          (m : ℝ) * ((Real.log (r.val : ℝ) - Real.log (p.val : ℝ)) * t) := by
        rw [hm, hn]; ring
      have h2 : (((m : ℝ) - (n : ℝ)) * Real.log (p.val : ℝ) + (n : ℝ) * Real.log (q.val : ℝ) +
          -(m : ℝ) * Real.log (r.val : ℝ)) * t = 0 := by linarith
      exact (mul_eq_zero.mp h2).resolve_right ht
    exact primeCombination_ne_zero f hf_inj Finset.univ hf_prime k
      ⟨2, Finset.mem_univ 2, by simp [k, hm_ne]⟩ hcomb
  · rintro rfl
    rw [equalCutAmp_zero (by omega), norm_one]

/-- Elementary lower bound on the prime counting function from Bertrand's postulate:
for every `k : ℕ`, there are at least `k` primes `≤ 2 ^ k`. -/
lemma primeCounting_two_pow_ge (k : ℕ) : k ≤ Nat.primeCounting (2 ^ k) := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    obtain ⟨p, hp, hgt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (2 ^ k) (by positivity)
    have hle' : p ≤ 2 ^ (k + 1) := by simpa [pow_succ, mul_comm] using hle
    have hsub : primeClocks (2 ^ k) ⊆ primeClocks (2 ^ (k + 1)) := by
      intro q hq
      simp only [primeClocks, Finset.mem_filter, Finset.mem_range] at hq ⊢
      exact ⟨lt_of_lt_of_le hq.1 (Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) (Nat.le_succ k)) 1), hq.2⟩
    have hmem : p ∈ primeClocks (2 ^ (k + 1)) := by
      simp only [primeClocks, Finset.mem_filter, Finset.mem_range]
      exact ⟨Nat.lt_succ_of_le hle', hp⟩
    have hnmem : p ∉ primeClocks (2 ^ k) := by
      simp only [primeClocks, Finset.mem_filter, Finset.mem_range, not_and]
      intro hlt _
      omega
    have hcard : (primeClocks (2 ^ k)).card + 1 ≤ (primeClocks (2 ^ (k + 1))).card := by
      have hss : insert p (primeClocks (2 ^ k)) ⊆ primeClocks (2 ^ (k + 1)) :=
        Finset.insert_subset hmem hsub
      have := Finset.card_le_card hss
      rwa [Finset.card_insert_of_notMem hnmem] at this
    rw [primeClocks_card, primeClocks_card] at hcard
    omega

/-- Elementary consequence of Bertrand's postulate: `log P ≤ (π(P) + 1) · log 2` for every `P ≥ 1`. -/
lemma log_le_primeCounting_add_one_mul_log_two {P : ℕ} (hP : 1 ≤ P) :
    Real.log (P : ℝ) ≤ ((Nat.primeCounting P : ℝ) + 1) * Real.log 2 := by
  set k : ℕ := Nat.log 2 P
  have hk_le : 2 ^ k ≤ P := Nat.pow_log_le_self 2 (by omega)
  have hk_lt : P < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide) P
  have hpi : k ≤ Nat.primeCounting P :=
    (primeCounting_two_pow_ge k).trans (Nat.monotone_primeCounting hk_le)
  have hPpos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP
  have hlog_lt : Real.log (P : ℝ) ≤ Real.log ((2 ^ (k + 1) : ℕ) : ℝ) :=
    Real.log_le_log hPpos (by exact_mod_cast hk_lt.le)
  have hlog2pow : Real.log ((2 ^ (k + 1) : ℕ) : ℝ) = ((k : ℝ) + 1) * Real.log 2 := by
    rw [Nat.cast_pow, Real.log_pow]
    push_cast
    ring
  rw [hlog2pow] at hlog_lt
  have hkR : (k : ℝ) ≤ (Nat.primeCounting P : ℝ) := by exact_mod_cast hpi
  nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]

/-- Key growth lemma: for every `c > 0`, `exp (c · π(P)) / log P → +∞` as `P → ∞`. -/
lemma tendsto_exp_primeCounting_div_log {c : ℝ} (hc : 0 < c) :
    Tendsto (fun P : ℕ => Real.exp (c * (Nat.primeCounting P : ℝ)) / Real.log (P : ℝ)) atTop atTop := by
  set a : ℝ := c / 2
  have ha : 0 < a := half_pos hc
  set m : ℝ := min 1 a
  have hm : 0 < m := lt_min zero_lt_one ha
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hlow : Tendsto (fun P : ℕ => (m / Real.log 2) * Real.exp (a * (Nat.primeCounting P : ℝ)))
      atTop atTop := by
    have h1 : Tendsto (fun P : ℕ => a * (Nat.primeCounting P : ℝ)) atTop atTop :=
      (tendsto_natCast_atTop_atTop.comp Nat.tendsto_primeCounting).const_mul_atTop ha
    exact (Real.tendsto_exp_atTop.comp h1).const_mul_atTop (div_pos hm hlog2)
  refine tendsto_atTop_mono' atTop ?_ hlow
  filter_upwards [eventually_ge_atTop 2] with P hP
  have hlogP_pos : 0 < Real.log (P : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < P))
  set x : ℝ := (Nat.primeCounting P : ℝ)
  have hx : 0 ≤ x := Nat.cast_nonneg _
  have hexp1 : 1 + a * x ≤ Real.exp (a * x) := by linarith [Real.add_one_le_exp (a * x)]
  have hmx : m * (x + 1) ≤ 1 + a * x := by
    have hm1 : m ≤ 1 := min_le_left _ _
    have hma : m ≤ a := min_le_right _ _
    nlinarith
  have hsplit : Real.exp (c * x) = Real.exp (a * x) * Real.exp (a * x) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hnum : m * (x + 1) * Real.exp (a * x) ≤ Real.exp (c * x) := by
    rw [hsplit]
    exact mul_le_mul_of_nonneg_right (hmx.trans hexp1) (Real.exp_pos _).le
  have hlog_bound : Real.log (P : ℝ) ≤ (x + 1) * Real.log 2 :=
    log_le_primeCounting_add_one_mul_log_two (by omega)
  have hden_pos : 0 < (x + 1) * Real.log 2 := mul_pos (by linarith) hlog2
  calc (m / Real.log 2) * Real.exp (a * x)
      = (m * (x + 1) * Real.exp (a * x)) / ((x + 1) * Real.log 2) := by
        field_simp [hlog2.ne', (show x + 1 ≠ 0 by linarith)]
    _ ≤ Real.exp (c * x) / ((x + 1) * Real.log 2) :=
        div_le_div_of_nonneg_right hnum hden_pos.le
    _ ≤ Real.exp (c * x) / Real.log (P : ℝ) :=
        div_le_div_of_nonneg_left (Real.exp_pos _).le hlogP_pos hlog_bound

/-- **Lipschitz-block volume lower bound.**
If every block `(k * L, (k + 1) * L]` (`k : ℕ`) contains a point `t` whose closed `r`-ball
`[t - r, t + r]` lies inside `S`, then for every `K ≥ 1`, the fraction of `(0, K * L]` spent in
`S` is at least `min r (L / 2) / L`. -/
private lemma block_density_lower_bound {S : Set ℝ} {L r : ℝ} (hL : 0 < L) (hr : 0 < r)
    (hcover : ∀ a : ℝ, ∃ t ∈ Set.Ioc a (a + L), Set.Icc (t - r) (t + r) ⊆ S)
    {K : ℕ} (hK : 1 ≤ K) :
    min r (L / 2) / L ≤ volume.real (S ∩ Set.Ioc 0 ((K : ℝ) * L)) / ((K : ℝ) * L) := by
  set δ : ℝ := min r (L / 2) with hδ_def
  have hδ_pos : 0 < δ := lt_min hr (half_pos hL)
  have hδ_r : δ ≤ r := min_le_left _ _
  have hδ_L : δ ≤ L / 2 := min_le_right _ _
  have hpick : ∀ k : Fin K, ∃ J : Set ℝ, MeasurableSet J ∧
      J ⊆ S ∩ Set.Ioc ((k.val : ℝ) * L) (((k.val : ℝ) + 1) * L) ∧
      volume J = ENNReal.ofReal δ := by
    intro k
    obtain ⟨t, ht_mem, ht_sub⟩ := hcover ((k.val : ℝ) * L)
    by_cases hmid : t ≤ (k.val : ℝ) * L + L / 2
    · refine ⟨Set.Ioc t (t + δ), measurableSet_Ioc, ?_, ?_⟩
      · intro u hu
        refine ⟨ht_sub ⟨by linarith [hu.1], by linarith [hu.2]⟩, ?_, ?_⟩
        · exact lt_trans ht_mem.1 hu.1
        · linarith [hu.2]
      · rw [Real.volume_Ioc, add_sub_cancel_left]
    · refine ⟨Set.Ioc (t - δ) t, measurableSet_Ioc, ?_, ?_⟩
      · intro u hu
        refine ⟨ht_sub ⟨by linarith [hu.1], by linarith [hu.2]⟩, ?_, ?_⟩
        · linarith [hu.1]
        · exact hu.2.trans (by linarith [ht_mem.2])
      · rw [Real.volume_Ioc, sub_sub_cancel]
  choose J hJ_meas hJ_sub hJ_vol using hpick
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin K)) J := by
    intro i _ j _ hij
    rw [Function.onFun, Set.disjoint_left]
    intro u hui huj
    have hi := (hJ_sub i hui).2
    have hj := (hJ_sub j huj).2
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · have h1 : ((i.val : ℝ) + 1) ≤ (j.val : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      have h2 : ((i.val : ℝ) + 1) * L ≤ (j.val : ℝ) * L := mul_le_mul_of_nonneg_right h1 hL.le
      linarith [hi.2, hj.1]
    · have h1 : ((j.val : ℝ) + 1) ≤ (i.val : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
      have h2 : ((j.val : ℝ) + 1) * L ≤ (i.val : ℝ) * L := mul_le_mul_of_nonneg_right h1 hL.le
      linarith [hj.2, hi.1]
  have hunion_sub : (⋃ k ∈ (Finset.univ : Finset (Fin K)), J k) ⊆ S ∩ Set.Ioc 0 ((K : ℝ) * L) := by
    intro u hu
    simp only [Set.mem_iUnion, Finset.mem_univ, exists_prop, true_and] at hu
    obtain ⟨k, huk⟩ := hu
    have hk := hJ_sub k huk
    refine ⟨hk.1, ?_, ?_⟩
    · exact lt_of_le_of_lt (mul_nonneg (Nat.cast_nonneg k.val) hL.le) hk.2.1
    · have hk1 : ((k.val : ℝ) + 1) ≤ (K : ℝ) := by exact_mod_cast Nat.succ_le_of_lt k.isLt
      exact hk.2.2.trans (mul_le_mul_of_nonneg_right hk1 hL.le)
  have hvol_union : volume (⋃ k ∈ (Finset.univ : Finset (Fin K)), J k) =
      ENNReal.ofReal ((K : ℝ) * δ) := by
    rw [measure_biUnion_finset hdisj (fun k _ => hJ_meas k)]
    simp only [hJ_vol, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg K), ENNReal.ofReal_natCast]
  have hfin : volume (S ∩ Set.Ioc 0 ((K : ℝ) * L)) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (measure_mono Set.inter_subset_right)
    rw [Real.volume_Ioc]
    exact ENNReal.ofReal_ne_top
  have hvol_le : (K : ℝ) * δ ≤ volume.real (S ∩ Set.Ioc 0 ((K : ℝ) * L)) := by
    rw [measureReal_def]
    have h := ENNReal.toReal_mono hfin (measure_mono hunion_sub)
    rwa [hvol_union, ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg K) hδ_pos.le)] at h
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hKL : 0 < (K : ℝ) * L := mul_pos hKpos hL
  calc δ / L = ((K : ℝ) * δ) / ((K : ℝ) * L) := by field_simp [hKpos.ne', hL.ne']
    _ ≤ volume.real (S ∩ Set.Ioc 0 ((K : ℝ) * L)) / ((K : ℝ) * L) :=
        div_le_div_of_nonneg_right hvol_le hKL.le

/-- **THEOREM (Part 2, growing recurrence wait for equal-weight cut amplitude).**
Fix `0 < ε < 1` and `P ≥ 2` with `2 * exp (-(1 - ε)² * π(P)) < 1 / 2`.
If `L > 0` is any uniform wait bound such that every interval `(a, a + L]` contains an
`(ε/2)`-return `‖equalCutAmp P t - 1‖ ≤ ε / 2`, then
`(ε / (4 log P)) * exp ((1 - ε)² * π(P)) ≤ L`. -/
theorem equalCutAmp_wait_lower_bound {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {P : ℕ} (hP : 2 ≤ P)
    (hsmall : 2 * Real.exp (-((1 - ε) ^ 2 * (Nat.primeCounting P : ℝ))) < 1 / 2)
    {L : ℝ} (hL : 0 < L)
    (hcover : ∀ a : ℝ, ∃ t ∈ Set.Ioc a (a + L), ‖equalCutAmp P t - 1‖ ≤ ε / 2) :
    (ε / (4 * Real.log (P : ℝ))) * Real.exp ((1 - ε) ^ 2 * (Nat.primeCounting P : ℝ)) ≤ L := by
  have hlogP : 0 < Real.log (P : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < P))
  have hpi_pos : 0 < Nat.primeCounting P := by
    have h2 : 1 ≤ Nat.primeCounting 2 := primeCounting_two_pow_ge 1
    exact Nat.lt_of_lt_of_le (by omega) (Nat.monotone_primeCounting hP)
  have hpiR : (0 : ℝ) < (Nat.primeCounting P : ℝ) := by exact_mod_cast hpi_pos
  set r : ℝ := ε / (2 * Real.log (P : ℝ)) with hr_def
  have hr_pos : 0 < r := div_pos hε0 (by positivity)
  set c : ℝ := 1 - ε with hc_def
  have hc_pos : 0 < c := sub_pos.mpr hε1
  set S : Set ℝ := {u : ℝ | c * (Nat.primeCounting P : ℝ) ≤ primeReading P u} with hS_def
  -- Show every `(ε/2)`-return of `equalCutAmp P` gives a radius-`r` ball inside `S`.
  have hcoverS : ∀ a : ℝ, ∃ t ∈ Set.Ioc a (a + L), Set.Icc (t - r) (t + r) ⊆ S := by
    intro a
    obtain ⟨t, ht_mem, ht_ret⟩ := hcover a
    refine ⟨t, ht_mem, fun u hu => ?_⟩
    have hre_t : 1 - (equalCutAmp P t).re ≤ ε / 2 := by
      have h1 : (1 - equalCutAmp P t).re ≤ ‖1 - equalCutAmp P t‖ := Complex.re_le_norm _
      rw [Complex.sub_re, Complex.one_re, norm_sub_rev] at h1
      exact h1.trans ht_ret
    rw [equalCutAmp_re] at hre_t
    have hread_t : (1 - ε / 2) * (Nat.primeCounting P : ℝ) ≤ primeReading P t := by
      have h := mul_le_mul_of_nonneg_right hre_t hpiR.le
      have hcancel : (Nat.primeCounting P : ℝ)⁻¹ * primeReading P t * (Nat.primeCounting P : ℝ) =
          primeReading P t := by field_simp [hpiR.ne']
      linarith
    have hlip : |primeReading P u - primeReading P t| ≤
        (Nat.primeCounting P : ℝ) * Real.log (P : ℝ) * |u - t| := by
      change |∑ p ∈ primeClocks P, Real.cos (u * Real.log (p : ℝ)) -
          ∑ p ∈ primeClocks P, Real.cos (t * Real.log (p : ℝ))| ≤ _
      rw [← Finset.sum_sub_distrib]
      calc |∑ p ∈ primeClocks P, (Real.cos (u * Real.log (p : ℝ)) - Real.cos (t * Real.log (p : ℝ)))|
          ≤ ∑ p ∈ primeClocks P, |Real.cos (u * Real.log (p : ℝ)) - Real.cos (t * Real.log (p : ℝ))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ p ∈ primeClocks P, Real.log (P : ℝ) * |u - t| := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hp_prime : p.Prime := primeClocks_prime P p hp
            have hp_le : p ≤ P := by
              simp only [primeClocks, Finset.mem_filter, Finset.mem_range] at hp
              omega
            have hlog_le : Real.log (p : ℝ) ≤ Real.log (P : ℝ) :=
              Real.log_le_log (by exact_mod_cast hp_prime.pos) (by exact_mod_cast hp_le)
            have hlog_nonneg : 0 ≤ Real.log (p : ℝ) :=
              Real.log_nonneg (by exact_mod_cast hp_prime.one_le)
            have hcos : |Real.cos (u * Real.log (p : ℝ)) - Real.cos (t * Real.log (p : ℝ))| ≤
                |u * Real.log (p : ℝ) - t * Real.log (p : ℝ)| :=
              Real.abs_cos_sub_cos_le (u * Real.log (p : ℝ)) (t * Real.log (p : ℝ))
            calc |Real.cos (u * Real.log (p : ℝ)) - Real.cos (t * Real.log (p : ℝ))|
                ≤ |u * Real.log (p : ℝ) - t * Real.log (p : ℝ)| := hcos
              _ = |u - t| * Real.log (p : ℝ) := by
                  rw [← sub_mul, abs_mul, abs_of_nonneg hlog_nonneg]
              _ ≤ |u - t| * Real.log (P : ℝ) :=
                  mul_le_mul_of_nonneg_left hlog_le (abs_nonneg _)
              _ = Real.log (P : ℝ) * |u - t| := mul_comm _ _
        _ = (Nat.primeCounting P : ℝ) * Real.log (P : ℝ) * |u - t| := by
            rw [Finset.sum_const, primeClocks_card, nsmul_eq_mul, mul_assoc]
    have hut : |u - t| ≤ r := abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hdrift : |primeReading P u - primeReading P t| ≤ (ε / 2) * (Nat.primeCounting P : ℝ) := by
      calc |primeReading P u - primeReading P t|
          ≤ (Nat.primeCounting P : ℝ) * Real.log (P : ℝ) * r :=
            hlip.trans (mul_le_mul_of_nonneg_left hut (by positivity))
        _ = (ε / 2) * (Nat.primeCounting P : ℝ) := by rw [hr_def]; field_simp [hlogP.ne']
    have hdiff := (abs_le.mp hdrift).1
    show c * (Nat.primeCounting P : ℝ) ≤ primeReading P u
    rw [hc_def]
    linarith
  -- Compare block lower density with `AlignmentRare.alignment_fraction_le`.
  have hfreq : ∃ᶠ T : ℝ in atTop, min r (L / 2) / L ≤ alignFrac P (c * (Nat.primeCounting P : ℝ)) T := by
    rw [Filter.frequently_atTop]
    intro B
    obtain ⟨K, hK⟩ := exists_nat_gt (max B 0 / L)
    have hK1 : 1 ≤ max K 1 := le_max_right K 1
    set K' : ℕ := max K 1
    have hB : B ≤ (K' : ℝ) * L := by
      have h1 : max B 0 / L < (K' : ℝ) := hK.trans_le (by exact_mod_cast le_max_left K 1)
      have h2 := (div_lt_iff₀ hL).mp h1
      linarith [le_max_left B 0]
    refine ⟨(K' : ℝ) * L, hB, ?_⟩
    have hblk := block_density_lower_bound hL hr_pos hcoverS hK1
    refine hblk.trans ?_
    have hKL_pos : 0 < (K' : ℝ) * L := mul_pos (by exact_mod_cast hK1) hL
    have hsub : S ∩ Set.Ioc 0 ((K' : ℝ) * L) ⊆
        {t : ℝ | t ∈ Set.Icc 0 ((K' : ℝ) * L) ∧ c * (Nat.primeCounting P : ℝ) ≤ primeReading P t} :=
      fun t ht => ⟨⟨ht.2.1.le, ht.2.2⟩, ht.1⟩
    have hfin : volume {t : ℝ | t ∈ Set.Icc 0 ((K' : ℝ) * L) ∧
        c * (Nat.primeCounting P : ℝ) ≤ primeReading P t} ≠ ⊤ := by
      refine ne_top_of_le_ne_top ?_ (measure_mono fun t ht => ht.1)
      rw [Real.volume_Icc]
      exact ENNReal.ofReal_ne_top
    rw [alignFrac, measureReal_def]
    exact div_le_div_of_nonneg_right (ENNReal.toReal_mono hfin (measure_mono hsub)) hKL_pos.le
  have hbdd : IsBoundedUnder (· ≤ ·) atTop (fun T => alignFrac P (c * (Nat.primeCounting P : ℝ)) T) :=
    isBoundedUnder_of_eventually_le ((eventually_gt_atTop 0).mono fun _ hT => alignFrac_le_one P _ hT)
  have hlim_le : min r (L / 2) / L ≤ 2 * Real.exp (-(c ^ 2 * (Nat.primeCounting P : ℝ))) :=
    (le_limsup_of_frequently_le hfreq hbdd).trans (alignment_fraction_le hc_pos P)
  have hr_lt : r ≤ L / 2 := by
    by_contra hnot
    push Not at hnot
    have hmin : min r (L / 2) = L / 2 := min_eq_right hnot.le
    rw [hmin, show (L / 2) / L = (1 / 2 : ℝ) by field_simp [hL.ne']] at hlim_le
    linarith
  rw [min_eq_left hr_lt, hr_def] at hlim_le
  have hexp_pos : 0 < Real.exp (c ^ 2 * (Nat.primeCounting P : ℝ)) := Real.exp_pos _
  have hinv : Real.exp (-(c ^ 2 * (Nat.primeCounting P : ℝ))) =
      (Real.exp (c ^ 2 * (Nat.primeCounting P : ℝ)))⁻¹ := Real.exp_neg _
  rw [hinv] at hlim_le
  have hmul : ε / (2 * Real.log (P : ℝ)) / L * Real.exp (c ^ 2 * (Nat.primeCounting P : ℝ)) ≤ 2 := by
    have := mul_le_mul_of_nonneg_right hlim_le hexp_pos.le
    rwa [mul_assoc, inv_mul_cancel₀ hexp_pos.ne', mul_one] at this
  have hdiv : ε / (4 * Real.log (P : ℝ)) * Real.exp (c ^ 2 * (Nat.primeCounting P : ℝ)) / L ≤ 1 := by
    linarith [show ε / (4 * Real.log (P : ℝ)) * Real.exp (c ^ 2 * (Nat.primeCounting P : ℝ)) / L =
      (ε / (2 * Real.log (P : ℝ)) / L * Real.exp (c ^ 2 * (Nat.primeCounting P : ℝ))) / 2 by ring]
  exact (div_le_one hL).mp hdiv

/-- **THEOREM (Part 2, the wait lower bound diverges as `P → ∞`).**
For every fixed `0 < ε < 1`, the explicit lower bound
`(ε / (4 log P)) * exp ((1 - ε)² * π(P))` tends to `+∞` as `P → ∞`. -/
theorem equalCutAmp_wait_lower_bound_tendsto_atTop {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    Tendsto (fun P : ℕ =>
      (ε / (4 * Real.log (P : ℝ))) * Real.exp ((1 - ε) ^ 2 * (Nat.primeCounting P : ℝ)))
      atTop atTop := by
  have hc : 0 < (1 - ε) ^ 2 := sq_pos_of_pos (sub_pos.mpr hε1)
  have h := (tendsto_exp_primeCounting_div_log hc).const_mul_atTop (show 0 < ε / 4 by positivity)
  refine h.congr fun P => ?_
  ring

/-- **THEOREM (Part 2, no uniform return-wait bound in `P`).**
For every fixed `0 < ε < 1` and every candidate wait bound `L > 0`, for all sufficiently large
`P` there exists a starting time `a : ℝ` whose `(a, a + L]` window contains no `(ε/2)`-return
of the equal-weight prime cut `equalCutAmp P`. -/
theorem equalCutAmp_no_uniform_wait_bound {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {L : ℝ} (hL : 0 < L) :
    ∀ᶠ P : ℕ in atTop, ∃ a : ℝ, ∀ t ∈ Set.Ioc a (a + L), ε / 2 < ‖equalCutAmp P t - 1‖ := by
  have hsmall : ∀ᶠ P : ℕ in atTop,
      2 * Real.exp (-((1 - ε) ^ 2 * (Nat.primeCounting P : ℝ))) < 1 / 2 := by
    have h1 : Tendsto (fun P : ℕ => (1 - ε) ^ 2 * (Nat.primeCounting P : ℝ)) atTop atTop :=
      (tendsto_natCast_atTop_atTop.comp Nat.tendsto_primeCounting).const_mul_atTop
        (sq_pos_of_pos (sub_pos.mpr hε1))
    have h2 : Tendsto (fun P : ℕ => 2 * Real.exp (-((1 - ε) ^ 2 * (Nat.primeCounting P : ℝ))))
        atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul 2
    exact (tendsto_order.mp h2).2 (1 / 2) (by norm_num)
  have hbig : ∀ᶠ P : ℕ in atTop,
      L < (ε / (4 * Real.log (P : ℝ))) * Real.exp ((1 - ε) ^ 2 * (Nat.primeCounting P : ℝ)) :=
    (tendsto_atTop.mp (equalCutAmp_wait_lower_bound_tendsto_atTop hε0 hε1) (L + 1)).mono
      fun _ h => lt_of_lt_of_le (by linarith) h
  filter_upwards [eventually_ge_atTop 2, hsmall, hbig] with P hP hs hb
  by_contra hcov
  push Not at hcov
  have hle := equalCutAmp_wait_lower_bound hε0 hε1 hP hs hL hcov
  linarith

/-- **THEOREM (Part 2, torus-volume lower bound on simultaneous phase-return wait).**
For fixed `0 < δ < π` and `P ≥ 2` with `(δ / π) ^ π(P) < 1 / 2`, any uniform wait bound `L > 0`
such that every interval `(a, a + L]` contains a simultaneous `(δ / 2)`-visit of all primes
`p ≤ P` satisfies `(δ / (3 log P)) * (π / δ) ^ π(P) ≤ L`. -/
theorem phaseBox_wait_lower_bound {δ : ℝ} (hδ0 : 0 < δ) (hδpi : δ < Real.pi)
    {P : ℕ} (hP : 2 ≤ P) (hsmall : (δ / Real.pi) ^ Nat.primeCounting P < 1 / 2)
    {L : ℝ} (hL : 0 < L)
    (hcover : ∀ a : ℝ, ∃ t ∈ Set.Ioc a (a + L), t ∈ visits (0 : Torus (primeFinset P)) (δ / 2)) :
    (δ / (3 * Real.log (P : ℝ))) * (Real.pi / δ) ^ Nat.primeCounting P ≤ L := by
  have hlogP : 0 < Real.log (P : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < P))
  set r : ℝ := δ / (3 * Real.log (P : ℝ)) with hr_def
  have hr_pos : 0 < r := div_pos hδ0 (by positivity)
  have hcoverS : ∀ a : ℝ, ∃ t ∈ Set.Ioc a (a + L),
      Set.Icc (t - r) (t + r) ⊆ visits (0 : Torus (primeFinset P)) δ := by
    intro a
    obtain ⟨t, ht_mem, ht_vis⟩ := hcover a
    refine ⟨t, ht_mem, fun u hu p => ?_⟩
    have hp_le : p.val.val ≤ P := mem_primeFinset_iff.mp p.property
    have hlog_le : Real.log (p.val.val : ℝ) ≤ Real.log (P : ℝ) :=
      Real.log_le_log (by exact_mod_cast p.val.property.pos) (by exact_mod_cast hp_le)
    have hlog_nonneg : 0 ≤ Real.log (p.val.val : ℝ) := (prime_log_pos p.val).le
    have hstep : dist (primeFlow u p.val) (primeFlow t p.val) ≤ |u - t| * Real.log (P : ℝ) := by
      rw [dist_eq_norm, primeFlow, primeFlow, ← AddCircle.coe_sub, ← sub_mul]
      calc ‖(((u - t) * Real.log (p.val.val : ℝ) : ℝ) : Phase)‖
          ≤ ‖(u - t) * Real.log (p.val.val : ℝ)‖ := QuotientAddGroup.norm_mk_le_norm
        _ = |u - t| * Real.log (p.val.val : ℝ) := by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hlog_nonneg]
        _ ≤ |u - t| * Real.log (P : ℝ) := mul_le_mul_of_nonneg_left hlog_le (abs_nonneg _)
    have hut : |u - t| ≤ r := abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hstep' : dist (primeFlow u p.val) (primeFlow t p.val) ≤ δ / 3 := by
      calc dist (primeFlow u p.val) (primeFlow t p.val)
          ≤ r * Real.log (P : ℝ) := hstep.trans (mul_le_mul_of_nonneg_right hut hlogP.le)
        _ = δ / 3 := by rw [hr_def]; field_simp [hlogP.ne']
    calc dist (primeFlow u p.val) (0 : Phase)
        ≤ dist (primeFlow u p.val) (primeFlow t p.val) + dist (primeFlow t p.val) 0 :=
          dist_triangle _ _ _
      _ < δ / 3 + δ / 2 := add_lt_add_of_le_of_lt hstep' (ht_vis p)
      _ < δ := by linarith
  have hlim := visit_density (0 : Torus (primeFinset P)) hδ0
  rw [box_volume (0 : Torus (primeFinset P)) hδ0, card_primeFinset,
    min_eq_right ((div_lt_one Real.pi_pos).mpr hδpi).le] at hlim
  have hsubseq : Tendsto (fun K : ℕ =>
      volume.real (visits (0 : Torus (primeFinset P)) δ ∩ Set.Ioc 0 ((K : ℝ) * L)) / ((K : ℝ) * L))
      atTop (𝓝 ((δ / Real.pi) ^ Nat.primeCounting P)) :=
    hlim.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hL)
  have hle : min r (L / 2) / L ≤ (δ / Real.pi) ^ Nat.primeCounting P :=
    ge_of_tendsto hsubseq (eventually_ge_atTop 1 |>.mono fun K hK =>
      block_density_lower_bound hL hr_pos hcoverS hK)
  have hr_lt : r ≤ L / 2 := by
    by_contra hnot
    push Not at hnot
    rw [min_eq_right hnot.le, show (L / 2) / L = (1 / 2 : ℝ) by field_simp [hL.ne']] at hle
    linarith
  rw [min_eq_left hr_lt, hr_def] at hle
  have hpow_pos : 0 < (Real.pi / δ) ^ Nat.primeCounting P := by positivity
  have hinv : (δ / Real.pi) ^ Nat.primeCounting P =
      ((Real.pi / δ) ^ Nat.primeCounting P)⁻¹ := by
    rw [← inv_pow, inv_div]
  rw [hinv] at hle
  have hmul : (δ / (3 * Real.log (P : ℝ))) * (Real.pi / δ) ^ Nat.primeCounting P / L ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hle hpow_pos.le
    rw [inv_mul_cancel₀ hpow_pos.ne'] at this
    linarith [show (δ / (3 * Real.log (P : ℝ))) * (Real.pi / δ) ^ Nat.primeCounting P / L =
      δ / (3 * Real.log (P : ℝ)) / L * (Real.pi / δ) ^ Nat.primeCounting P by ring]
  exact (div_le_one hL).mp hmul

/-- **THEOREM (Part 2, the torus-volume phase-wait lower bound diverges as `P → ∞`).** -/
theorem phaseBox_wait_lower_bound_tendsto_atTop {δ : ℝ} (hδ0 : 0 < δ) (hδpi : δ < Real.pi) :
    Tendsto (fun P : ℕ =>
      (δ / (3 * Real.log (P : ℝ))) * (Real.pi / δ) ^ Nat.primeCounting P) atTop atTop := by
  have hgt : 1 < Real.pi / δ := (one_lt_div hδ0).mpr hδpi
  have hc : 0 < Real.log (Real.pi / δ) := Real.log_pos hgt
  have h := (tendsto_exp_primeCounting_div_log hc).const_mul_atTop (show 0 < δ / 3 by positivity)
  refine h.congr fun P => ?_
  have hpow : Real.exp (Real.log (Real.pi / δ) * (Nat.primeCounting P : ℝ)) =
      (Real.pi / δ) ^ Nat.primeCounting P := by
    rw [mul_comm, Real.exp_nat_mul, Real.exp_log (by positivity)]
  rw [hpow]
  ring

/-- **THEOREM (Part 2, Haar measure of initial torus phases aligning within `[0, T]`).**
For any fixed horizon `T : ℝ`, radius `0 < δ < π`, and cutoff `P ≥ 2`, the Haar measure of
initial phase vectors `θ ∈ Torus (primeFinset P)` that reach `ball 0 (δ / 2)` at some time
`t ∈ [0, T]` is at most `(⌈T * log P / δ⌉₊ + 1) * (δ / π) ^ π(P)`. -/
theorem torus_early_alignment_measure_le {δ T : ℝ} (hδ0 : 0 < δ) (hδpi : δ < Real.pi)
    {P : ℕ} (hP : 2 ≤ P) :
    (torusMeasure (primeFinset P)).real
      {θ : Torus (primeFinset P) | ∃ t ∈ Set.Icc 0 T,
        θ + (fun p : ↥(primeFinset P) => primeFlow t p.val) ∈ ball (0 : Torus (primeFinset P)) (δ / 2)} ≤
      ((⌈T * Real.log (P : ℝ) / δ⌉₊ + 1 : ℕ) : ℝ) * (δ / Real.pi) ^ Nat.primeCounting P := by
  have hlogP : 0 < Real.log (P : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < P))
  set m : ℕ := ⌈T * Real.log (P : ℝ) / δ⌉₊ + 1 with hm_def
  set step : ℝ := δ / Real.log (P : ℝ) with hstep_def
  have hstep_pos : 0 < step := div_pos hδ0 hlogP
  -- Cover `[0, T]` with `m` half-grid centers `(j + 1/2) * step` (`j < m`), each within `step / 2` of any `t ∈ [0, T]`.
  let center (j : Fin m) : Torus (primeFinset P) :=
    -(fun p : ↥(primeFinset P) => primeFlow (((j.val : ℝ) + 1 / 2) * step) p.val)
  have hsub : {θ : Torus (primeFinset P) | ∃ t ∈ Set.Icc 0 T,
        θ + (fun p : ↥(primeFinset P) => primeFlow t p.val) ∈ ball (0 : Torus (primeFinset P)) (δ / 2)} ⊆
      ⋃ j ∈ (Finset.univ : Finset (Fin m)), ball (center j) δ := by
    intro θ ⟨t, ht, hball⟩
    set k : ℕ := ⌊t / step⌋₊
    have hk_le_real : (k : ℝ) ≤ t / step := Nat.floor_le (div_nonneg ht.1 hstep_pos.le)
    have hk_lt_real : t / step < (k : ℝ) + 1 := Nat.lt_floor_add_one (t / step)
    have hk_lt : k < m := by
      have h1 : t / step ≤ T * Real.log (P : ℝ) / δ := by
        rw [hstep_def, div_div_eq_mul_div]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ht.2 hlogP.le) hδ0.le
      have h3 : (k : ℝ) ≤ (⌈T * Real.log (P : ℝ) / δ⌉₊ : ℝ) :=
        (hk_le_real.trans h1).trans (Nat.le_ceil _)
      have h4 : k ≤ ⌈T * Real.log (P : ℝ) / δ⌉₊ := by exact_mod_cast h3
      omega
    refine Set.mem_iUnion₂.mpr ⟨⟨k, hk_lt⟩, Finset.mem_univ _, ?_⟩
    rw [mem_ball, dist_pi_lt_iff hδ0]
    rw [mem_ball, dist_pi_lt_iff (half_pos hδ0)] at hball
    intro p
    have hp_le : p.val.val ≤ P := mem_primeFinset_iff.mp p.property
    have hlog_le : Real.log (p.val.val : ℝ) ≤ Real.log (P : ℝ) :=
      Real.log_le_log (by exact_mod_cast p.val.property.pos) (by exact_mod_cast hp_le)
    have hlog_nonneg : 0 ≤ Real.log (p.val.val : ℝ) := (prime_log_pos p.val).le
    set tk : ℝ := ((k : ℝ) + 1 / 2) * step
    have htk_diff : |tk - t| ≤ step / 2 := by
      have hlo : (k : ℝ) * step ≤ t := (le_div_iff₀ hstep_pos).mp hk_le_real
      have hhi : t < ((k : ℝ) + 1) * step := (div_lt_iff₀ hstep_pos).mp hk_lt_real
      exact abs_le.mpr ⟨by dsimp [tk]; linarith, by dsimp [tk]; linarith⟩
    have hflow_step : dist (primeFlow tk p.val) (primeFlow t p.val) ≤ δ / 2 := by
      rw [dist_eq_norm, primeFlow, primeFlow, ← AddCircle.coe_sub, ← sub_mul]
      calc ‖(((tk - t) * Real.log (p.val.val : ℝ) : ℝ) : Phase)‖
          ≤ ‖(tk - t) * Real.log (p.val.val : ℝ)‖ := QuotientAddGroup.norm_mk_le_norm
        _ = |tk - t| * Real.log (p.val.val : ℝ) := by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hlog_nonneg]
        _ ≤ (step / 2) * Real.log (P : ℝ) :=
            mul_le_mul htk_diff hlog_le hlog_nonneg (half_pos hstep_pos).le
        _ = δ / 2 := by rw [hstep_def]; field_simp [hlogP.ne']
    have h1 : dist (θ p) (center ⟨k, hk_lt⟩ p) = dist (θ p + primeFlow tk p.val) (0 : Phase) := by
      simp only [center, tk, Pi.neg_apply, dist_eq_norm, sub_neg_eq_add, sub_zero]
    have h2 : dist (θ p + primeFlow tk p.val) (θ p + primeFlow t p.val) =
        dist (primeFlow tk p.val) (primeFlow t p.val) :=
      dist_add_left (θ p) _ _
    have h3 : dist (θ p + primeFlow t p.val) (0 : Phase) < δ / 2 := hball p
    rw [h1]
    calc dist (θ p + primeFlow tk p.val) (0 : Phase)
        ≤ dist (θ p + primeFlow tk p.val) (θ p + primeFlow t p.val) +
            dist (θ p + primeFlow t p.val) (0 : Phase) := dist_triangle _ _ _
      _ = dist (primeFlow tk p.val) (primeFlow t p.val) +
            dist (θ p + primeFlow t p.val) (0 : Phase) := by rw [h2]
      _ < δ / 2 + δ / 2 := add_lt_add_of_le_of_lt hflow_step h3
      _ = δ := add_halves δ
  calc (torusMeasure (primeFinset P)).real
        {θ : Torus (primeFinset P) | ∃ t ∈ Set.Icc 0 T,
          θ + (fun p : ↥(primeFinset P) => primeFlow t p.val) ∈
            ball (0 : Torus (primeFinset P)) (δ / 2)}
      ≤ (torusMeasure (primeFinset P)).real
          (⋃ j ∈ (Finset.univ : Finset (Fin m)), ball (center j) δ) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ j ∈ (Finset.univ : Finset (Fin m)),
          (torusMeasure (primeFinset P)).real (ball (center j) δ) :=
        measureReal_biUnion_finset_le _ _
    _ = (m : ℝ) * (δ / Real.pi) ^ Nat.primeCounting P := by
        have hterm : ∀ j : Fin m,
            (torusMeasure (primeFinset P)).real (ball (center j) δ) =
              (δ / Real.pi) ^ Nat.primeCounting P := fun j => by
          rw [box_volume (center j) hδ0, card_primeFinset,
            min_eq_right ((div_lt_one Real.pi_pos).mpr hδpi).le]
        rw [Finset.sum_congr rfl fun j _ => hterm j, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]

/-- **THEOREM (Part 2, early-alignment Haar measure tends to zero as `P → ∞`).**
For any fixed horizon `T ≥ 0` and angular radius `0 < δ < π`, the Haar measure of initial phase
vectors on `Torus (primeFinset P)` that reach `ball 0 (δ / 2)` within `[0, T]` tends to `0` as
`P → ∞`. -/
theorem torus_early_alignment_measure_tendsto_zero {δ T : ℝ} (hδ0 : 0 < δ) (hδpi : δ < Real.pi)
    (hT : 0 ≤ T) :
    Tendsto (fun P : ℕ =>
      (torusMeasure (primeFinset P)).real
        {θ : Torus (primeFinset P) | ∃ t ∈ Set.Icc 0 T,
          θ + (fun p : ↥(primeFinset P) => primeFlow t p.val) ∈
            ball (0 : Torus (primeFinset P)) (δ / 2)})
      atTop (𝓝 0) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set C : ℝ := (T / δ + 2 / Real.log 2) * (δ / 3) with hC_def
  have hinv_zero : Tendsto (fun P : ℕ =>
      ((δ / (3 * Real.log (P : ℝ))) * (Real.pi / δ) ^ Nat.primeCounting P)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (phaseBox_wait_lower_bound_tendsto_atTop hδ0 hδpi)
  have hup : Tendsto (fun P : ℕ =>
      C * ((δ / (3 * Real.log (P : ℝ))) * (Real.pi / δ) ^ Nat.primeCounting P)⁻¹) atTop (𝓝 0) := by
    simpa using hinv_zero.const_mul C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop 2] with P hP
  have hlogP : Real.log 2 ≤ Real.log (P : ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast hP)
  have hlogP_pos : 0 < Real.log (P : ℝ) := lt_of_lt_of_le hlog2 hlogP
  have hceil : ((⌈T * Real.log (P : ℝ) / δ⌉₊ + 1 : ℕ) : ℝ) ≤
      (T / δ + 2 / Real.log 2) * Real.log (P : ℝ) := by
    have hc1 : (⌈T * Real.log (P : ℝ) / δ⌉₊ : ℝ) < T * Real.log (P : ℝ) / δ + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have h2 : (2 : ℝ) ≤ (2 / Real.log 2) * Real.log (P : ℝ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
      linarith
    push_cast
    have hmul : T * Real.log (P : ℝ) / δ = (T / δ) * Real.log (P : ℝ) := by ring
    linarith
  have hpow_inv : (δ / Real.pi) ^ Nat.primeCounting P =
      ((Real.pi / δ) ^ Nat.primeCounting P)⁻¹ := by
    rw [← inv_pow, inv_div]
  refine (torus_early_alignment_measure_le hδ0 hδpi hP).trans ?_
  calc ((⌈T * Real.log (P : ℝ) / δ⌉₊ + 1 : ℕ) : ℝ) * (δ / Real.pi) ^ Nat.primeCounting P
      ≤ ((T / δ + 2 / Real.log 2) * Real.log (P : ℝ)) * (δ / Real.pi) ^ Nat.primeCounting P :=
        mul_le_mul_of_nonneg_right hceil (by positivity)
    _ = C * ((δ / (3 * Real.log (P : ℝ))) * (Real.pi / δ) ^ Nat.primeCounting P)⁻¹ := by
        rw [hC_def, hpow_inv, mul_inv, inv_div]
        field_simp [hδ0.ne', hlogP_pos.ne']

/-! ## Part 3 & 4: Infinite-mode Cesàro Parseval mean and whole-energy conservation -/

/-- **THEOREM (Part 4, whole reversibility).**
The prime-bath evolution is a reversible group action on complex mode amplitudes. -/
theorem wholeState_reversible (c : Nat.Primes → ℂ) (t : ℝ) :
    wholeState (wholeState c t) (-t) = c ∧ wholeState (wholeState c (-t)) t = c := by
  constructor <;> funext p <;> simp [wholeState, mul_assoc, ← primeMode_add, primeMode_zero]

/-- **THEOREM (Part 4, mode-wise energy conservation).**
Every prime oscillator preserves its individual amplitude squared `|ψ_p(t)|² = |c_p|²`. -/
theorem wholeState_norm_sq_eq (c : Nat.Primes → ℂ) (t : ℝ) (p : Nat.Primes) :
    ‖wholeState c t p‖ ^ 2 = ‖c p‖ ^ 2 := by
  rw [wholeState, norm_mul, norm_primeMode, mul_one]

/-- **THEOREM (Part 4, finite-cut whole energy conservation).**
The total energy `∑_{p ∈ s} |ψ_p(t)|²` on any finite prime set `s` is constant in time. -/
theorem wholeState_finite_energy_conserved (s : Finset Nat.Primes) (c : Nat.Primes → ℂ) (t : ℝ) :
    ∑ p ∈ s, ‖wholeState c t p‖ ^ 2 = ∑ p ∈ s, ‖c p‖ ^ 2 :=
  Finset.sum_congr rfl fun p _ => wholeState_norm_sq_eq c t p

/-- **THEOREM (Part 4, infinite-bath whole energy conservation).**
The total whole norm squared `∑'_p |ψ_p(t)|²` is identically constant in time. -/
theorem wholeState_energy_conserved (c : Nat.Primes → ℂ) (t : ℝ) :
    ∑' p : Nat.Primes, ‖wholeState c t p‖ ^ 2 = ∑' p : Nat.Primes, ‖c p‖ ^ 2 :=
  tsum_congr fun p => wholeState_norm_sq_eq c t p

/-- **THEOREM (Part 3, finite Wiener/Parseval Cesàro mean).**
For every finite prime set `s` and complex weights `w : Nat.Primes → ℂ`, the Cesàro time average
of `|∑_{p ∈ s} w_p e^{i t log p}|²` converges to `∑_{p ∈ s} |w_p|²`. Proved by orthogonality of
`e^{i (log p - log q) t}` using `log p ≠ log q` for distinct primes `p ≠ q`. -/
theorem finite_cesaro_parseval (s : Finset Nat.Primes) (w : Nat.Primes → ℂ) :
    Tendsto (fun T => timeAvg (fun t => ‖∑ p ∈ s, w p * primeMode p t‖ ^ 2) T)
      atTop (𝓝 (∑ p ∈ s, ‖w p‖ ^ 2)) := by
  have hcomplex : Tendsto
      (fun T => timeAvg (fun t => ((‖∑ p ∈ s, w p * primeMode p t‖ ^ 2 : ℝ) : ℂ)) T)
      atTop (𝓝 ((∑ p ∈ s, ‖w p‖ ^ 2 : ℝ) : ℂ)) := by
    have hexpand : ∀ t : ℝ, ((‖∑ p ∈ s, w p * primeMode p t‖ ^ 2 : ℝ) : ℂ) =
        ∑ pq ∈ s ×ˢ s, (w pq.1 * star (w pq.2)) *
          Complex.exp (Complex.I * (((Real.log (pq.1.val : ℝ) - Real.log (pq.2.val : ℝ)) * t : ℝ) : ℂ)) := by
      intro t
      rw [Complex.sq_norm, Complex.normSq_eq_conj_mul_self, mul_comm, ← Complex.star_def,
        star_sum, Finset.sum_mul, Finset.sum_product]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [star_mul', ← primeMode_mul_star]
      ring
    simp_rw [hexpand]
    have hsum_val : ((∑ p ∈ s, ‖w p‖ ^ 2 : ℝ) : ℂ) =
        ∑ pq ∈ s ×ˢ s, (w pq.1 * star (w pq.2)) *
          (if Real.log (pq.1.val : ℝ) - Real.log (pq.2.val : ℝ) = 0 then (1 : ℂ) else 0) := by
      rw [Finset.sum_product, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [Finset.sum_eq_single p]
      · simp [Complex.sq_norm, Complex.normSq_eq_conj_mul_self, mul_comm]
      · intro q _ hqp
        have hne : Real.log (p.val : ℝ) - Real.log (q.val : ℝ) ≠ 0 :=
          fun h => hqp (prime_log_inj (sub_eq_zero.mp h)).symm
        simp [hne]
      · intro hnot
        exact (hnot hp).elim
    rw [hsum_val]
    refine tendsto_timeAvg_sum (s ×ˢ s)
      (fun pq t => (w pq.1 * star (w pq.2)) *
        Complex.exp (Complex.I * (((Real.log (pq.1.val : ℝ) - Real.log (pq.2.val : ℝ)) * t : ℝ) : ℂ)))
      (fun pq => (w pq.1 * star (w pq.2)) *
        (if Real.log (pq.1.val : ℝ) - Real.log (pq.2.val : ℝ) = 0 then (1 : ℂ) else 0))
      (fun pq _ => by fun_prop)
      (fun pq _ => ?_)
    set ω : ℝ := Real.log (pq.1.val : ℝ) - Real.log (pq.2.val : ℝ)
    have hmul : (fun T => timeAvg (fun t => (w pq.1 * star (w pq.2)) *
        Complex.exp (Complex.I * ((ω * t : ℝ) : ℂ))) T) =
      fun T => (w pq.1 * star (w pq.2)) *
        timeAvg (fun t => Complex.exp (Complex.I * ((ω : ℂ) * (t : ℂ)))) T := by
      funext T
      have harg : (fun t : ℝ => (w pq.1 * star (w pq.2)) *
          Complex.exp (Complex.I * ((ω * t : ℝ) : ℂ))) =
        fun t : ℝ => (w pq.1 * star (w pq.2)) *
          Complex.exp (Complex.I * ((ω : ℂ) * (t : ℂ))) := by
        funext t
        rw [Complex.ofReal_mul]
      rw [harg]
      exact TimeLineFourth.timeAvg_const_mul _ _ _
    change Tendsto (fun T => timeAvg (fun t => (w pq.1 * star (w pq.2)) *
        Complex.exp (Complex.I * ((ω * t : ℝ) : ℂ))) T)
      atTop (𝓝 ((w pq.1 * star (w pq.2)) * (if ω = 0 then (1 : ℂ) else 0)))
    rw [hmul]
    exact (tendsto_const_nhds (x := w pq.1 * star (w pq.2))).mul (tendsto_timeAvg_exp ω)
  have hre := (Complex.continuous_re.tendsto _).comp hcomplex
  refine hre.congr fun T => ?_
  simp only [Function.comp_apply, TimeLineFourth.timeAvg_ofReal, Complex.ofReal_re]

/-- If `w : Nat.Primes → ℂ` is absolutely summable, then `‖w p‖²` is also summable. -/
lemma summable_norm_sq_of_summable_norm {w : Nat.Primes → ℂ}
    (hw : Summable (fun p : Nat.Primes => ‖w p‖)) :
    Summable (fun p : Nat.Primes => ‖w p‖ ^ 2) := by
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun p => ?_)
    (hw.mul_left (∑' q : Nat.Primes, ‖w q‖))
  have hle : ‖w p‖ ≤ ∑' q : Nat.Primes, ‖w q‖ :=
    hw.le_tsum p (fun q _ => norm_nonneg _)
  rw [sq]
  exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)

/-- **THEOREM (Part 3, infinite Wiener/Parseval Cesàro mean).**
For any absolutely summable family `w : Nat.Primes → ℂ`, the Cesàro time average of
`|∑'_p w_p e^{i t log p}|²` converges to `∑'_p |w_p|²`. -/
theorem tsum_cesaro_parseval {w : Nat.Primes → ℂ}
    (hw : Summable (fun p : Nat.Primes => ‖w p‖)) :
    Tendsto (fun T => timeAvg (fun t => ‖∑' p : Nat.Primes, w p * primeMode p t‖ ^ 2) T)
      atTop (𝓝 (∑' p : Nat.Primes, ‖w p‖ ^ 2)) := by
  set f : ℝ → ℂ := fun t => ∑' p : Nat.Primes, w p * primeMode p t
  have hsum_t : ∀ t : ℝ, Summable (fun p : Nat.Primes => w p * primeMode p t) := fun t =>
    Summable.of_norm (by simpa [norm_mul, norm_primeMode] using hw)
  have hf_cont : Continuous f :=
    continuous_tsum (fun p => continuous_const.mul (continuous_primeMode p)) hw
      (fun p t => by rw [norm_mul, norm_primeMode, mul_one])
  have hw2 : Summable (fun p : Nat.Primes => ‖w p‖ ^ 2) := summable_norm_sq_of_summable_norm hw
  set M : ℝ := ∑' p : Nat.Primes, ‖w p‖
  have hM : 0 ≤ M := tsum_nonneg fun _ => norm_nonneg _
  have hf_bound : ∀ t : ℝ, ‖f t‖ ≤ M := fun t =>
    (norm_tsum_le_tsum_norm (by simpa [norm_mul, norm_primeMode] using hw)).trans_eq
      (tsum_congr fun p => by rw [norm_mul, norm_primeMode, mul_one])
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Choose a finite prime set `s` making both the tail of `‖w p‖` and the tail of `‖w p‖²` small.
  have htail1 : Tendsto (fun s : Finset Nat.Primes => ∑ p ∈ s, ‖w p‖) atTop (𝓝 M) := hw.hasSum
  have htail2 : Tendsto (fun s : Finset Nat.Primes => ∑ p ∈ s, ‖w p‖ ^ 2) atTop
      (𝓝 (∑' p : Nat.Primes, ‖w p‖ ^ 2)) := hw2.hasSum
  set δ : ℝ := ε / (6 * (M + 1)) with hδ_def
  have hδ_pos : 0 < δ := div_pos hε (by positivity)
  have h1 : ∀ᶠ s : Finset Nat.Primes in atTop, dist (∑ p ∈ s, ‖w p‖) M < δ :=
    htail1 (Metric.ball_mem_nhds M hδ_pos)
  have hε3 : 0 < ε / 3 := by positivity
  have h2 : ∀ᶠ s : Finset Nat.Primes in atTop,
      dist (∑ p ∈ s, ‖w p‖ ^ 2) (∑' p : Nat.Primes, ‖w p‖ ^ 2) < ε / 3 :=
    htail2 (Metric.ball_mem_nhds _ hε3)
  obtain ⟨s, hs1, hs2⟩ := (h1.and h2).exists
  set fs : ℝ → ℂ := fun t => ∑ p ∈ s, w p * primeMode p t
  have hfs_cont : Continuous fs :=
    continuous_finsetSum s fun p _ => continuous_const.mul (continuous_primeMode p)
  have hfs_bound : ∀ t : ℝ, ‖fs t‖ ≤ M := fun t => by
    calc ‖fs t‖ ≤ ∑ p ∈ s, ‖w p * primeMode p t‖ := norm_sum_le _ _
      _ = ∑ p ∈ s, ‖w p‖ := Finset.sum_congr rfl fun p _ => by rw [norm_mul, norm_primeMode, mul_one]
      _ ≤ M := Summable.sum_le_tsum s (fun _ _ => norm_nonneg _) hw
  have hdiff_tail : ∀ t : ℝ, ‖f t - fs t‖ ≤ M - ∑ p ∈ s, ‖w p‖ := fun t => by
    have hsplit := (hsum_t t).sum_add_tsum_compl (s := s)
    have hsub : f t - fs t = ∑' p : ↥((s : Set Nat.Primes)ᶜ), w p.1 * primeMode p.1 t :=
      sub_eq_of_eq_add' hsplit.symm
    have hcompl : Summable (fun p : ↥((s : Set Nat.Primes)ᶜ) => ‖w p.1‖) :=
      hw.subtype _
    have hnorm_compl : ‖f t - fs t‖ ≤ ∑' p : ↥((s : Set Nat.Primes)ᶜ), ‖w p.1‖ := by
      rw [hsub]
      exact (norm_tsum_le_tsum_norm (by simpa [norm_mul, norm_primeMode] using hcompl)).trans_eq
        (tsum_congr fun p => by rw [norm_mul, norm_primeMode, mul_one])
    have hM_split : ∑ p ∈ s, ‖w p‖ + ∑' p : ↥((s : Set Nat.Primes)ᶜ), ‖w p.1‖ = M :=
      hw.sum_add_tsum_compl (s := s)
    linarith
  have hsq_unif : ∀ t : ℝ, |‖f t‖ ^ 2 - ‖fs t‖ ^ 2| < ε / 3 := fun t => by
    have htail_lt : M - ∑ p ∈ s, ‖w p‖ < δ := by
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr
        (Summable.sum_le_tsum s (fun _ _ => norm_nonneg _) hw))] at hs1
      exact hs1
    calc |‖f t‖ ^ 2 - ‖fs t‖ ^ 2|
        = |‖f t‖ - ‖fs t‖| * (‖f t‖ + ‖fs t‖) := by
          rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)), mul_comm]
      _ ≤ ‖f t - fs t‖ * (2 * M) :=
          mul_le_mul (abs_norm_sub_norm_le _ _) (by linarith [hf_bound t, hfs_bound t])
            (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
      _ ≤ (M - ∑ p ∈ s, ‖w p‖) * (2 * M) :=
          mul_le_mul_of_nonneg_right (hdiff_tail t) (by positivity)
      _ ≤ δ * (2 * M) :=
          mul_le_mul_of_nonneg_right htail_lt.le (by positivity)
      _ < ε / 3 := by
          rw [hδ_def]
          have hM1 : (M + 1) ≠ 0 := by positivity
          have : ε / (6 * (M + 1)) * (2 * M) = (ε / 3) * (M / (M + 1)) := by
            field_simp [hM1]
            ring
          rw [this]
          calc (ε / 3) * (M / (M + 1)) < (ε / 3) * 1 := by
                refine mul_lt_mul_of_pos_left ?_ (by positivity)
                rw [div_lt_one (by positivity)]; linarith
            _ = ε / 3 := mul_one _
  obtain ⟨T₀, hT₀⟩ := (Metric.tendsto_atTop.mp (finite_cesaro_parseval s w)) (ε / 3) (by positivity)
  refine ⟨max T₀ 1, fun T hT => ?_⟩
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one ((le_max_right T₀ 1).trans hT)
  have hT_ge : T₀ ≤ T := (le_max_left T₀ 1).trans hT
  have havg_diff : |timeAvg (fun t => ‖f t‖ ^ 2) T - timeAvg (fun t => ‖fs t‖ ^ 2) T| ≤ ε / 3 := by
    have hint1 : IntervalIntegrable (fun t => ‖f t‖ ^ 2) volume 0 T :=
      (by fun_prop : Continuous (fun t => ‖f t‖ ^ 2)).intervalIntegrable 0 T
    have hint2 : IntervalIntegrable (fun t => ‖fs t‖ ^ 2) volume 0 T :=
      (by fun_prop : Continuous (fun t => ‖fs t‖ ^ 2)).intervalIntegrable 0 T
    rw [timeAvg, timeAvg, smul_eq_mul, smul_eq_mul, ← mul_sub,
      ← intervalIntegral.integral_sub hint1 hint2,
      abs_mul, abs_of_pos (inv_pos.mpr hT_pos)]
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := T)
      (f := fun t => ‖f t‖ ^ 2 - ‖fs t‖ ^ 2) (C := ε / 3)
      (fun t _ => by simpa [Real.norm_eq_abs] using (hsq_unif t).le)
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos hT_pos] at hint
    calc T⁻¹ * |∫ t in (0 : ℝ)..T, (‖f t‖ ^ 2 - ‖fs t‖ ^ 2)|
        ≤ T⁻¹ * (ε / 3 * T) := mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr hT_pos.le)
      _ = ε / 3 := by field_simp [hT_pos.ne']
  have hfin_close : dist (timeAvg (fun t => ‖fs t‖ ^ 2) T) (∑ p ∈ s, ‖w p‖ ^ 2) < ε / 3 :=
    hT₀ T hT_ge
  rw [Real.dist_eq] at hfin_close hs2 ⊢
  calc |timeAvg (fun t => ‖f t‖ ^ 2) T - ∑' p : Nat.Primes, ‖w p‖ ^ 2|
      ≤ |timeAvg (fun t => ‖f t‖ ^ 2) T - timeAvg (fun t => ‖fs t‖ ^ 2) T| +
          |timeAvg (fun t => ‖fs t‖ ^ 2) T - ∑ p ∈ s, ‖w p‖ ^ 2| +
          |∑ p ∈ s, ‖w p‖ ^ 2 - ∑' p : Nat.Primes, ‖w p‖ ^ 2| := by
        have htri1 := abs_sub_le (timeAvg (fun t => ‖f t‖ ^ 2) T)
          (timeAvg (fun t => ‖fs t‖ ^ 2) T) (∑' p : Nat.Primes, ‖w p‖ ^ 2)
        have htri2 := abs_sub_le (timeAvg (fun t => ‖fs t‖ ^ 2) T)
          (∑ p ∈ s, ‖w p‖ ^ 2) (∑' p : Nat.Primes, ‖w p‖ ^ 2)
        linarith
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

/-- **THEOREM (Part 3, infinite-bath cut survival Cesàro mean).**
For any square-summable mode amplitude family `c : Nat.Primes → ℂ`, the Cesàro time average of
the cut survival energy `‖infCutAmp c t‖²` converges to `∑'_p ‖c p‖⁴`. -/
theorem infCutAmp_cesaro_mean {c : Nat.Primes → ℂ}
    (hc : Summable (fun p : Nat.Primes => ‖c p‖ ^ 2)) :
    Tendsto (fun T => timeAvg (fun t => ‖infCutAmp c t‖ ^ 2) T)
      atTop (𝓝 (∑' p : Nat.Primes, ‖c p‖ ^ 4)) := by
  let w : Nat.Primes → ℂ := fun p => ((‖c p‖ ^ 2 : ℝ) : ℂ)
  have hw : Summable (fun p : Nat.Primes => ‖w p‖) := by
    simpa [w, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)] using hc
  have h := tsum_cesaro_parseval hw
  have hpow : (fun p : Nat.Primes => ‖w p‖ ^ 2) = fun p : Nat.Primes => ‖c p‖ ^ 4 := by
    funext p
    simp only [w, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    ring
  simpa only [infCutAmp, w, hpow] using h

/-- **THEOREM (Part 3, strict energy drop with no single dominant mode).**
If `∑'_p ‖c p‖² = 1` and every single prime mode carries weight strictly less than `1`, then
the diagonal Cesàro limit `∑'_p ‖c p‖⁴` is strictly less than `1`. -/
theorem tsum_norm_pow_four_lt_one {c : Nat.Primes → ℂ}
    (hc : Summable (fun p : Nat.Primes => ‖c p‖ ^ 2))
    (hnorm : ∑' p : Nat.Primes, ‖c p‖ ^ 2 = 1)
    (hnoDom : ∀ p : Nat.Primes, ‖c p‖ ^ 2 < 1) :
    ∑' p : Nat.Primes, ‖c p‖ ^ 4 < 1 := by
  have hc4 : Summable (fun p : Nat.Primes => ‖c p‖ ^ 4) := by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun p => ?_) hc
    have h1 := (hnoDom p).le
    have h0 := sq_nonneg (‖c p‖)
    nlinarith
  have hex : ∃ p₀ : Nat.Primes, 0 < ‖c p₀‖ ^ 2 := by
    by_contra hall
    push Not at hall
    have hz : ∀ p : Nat.Primes, ‖c p‖ ^ 2 = 0 := fun p => le_antisymm (hall p) (sq_nonneg _)
    simp [hz] at hnorm
  obtain ⟨p₀, hp₀⟩ := hex
  rw [← hnorm]
  refine hc4.tsum_lt_tsum (i := p₀) (fun p => ?_) ?_ hc
  · have h1 := (hnoDom p).le
    have h0 := sq_nonneg (‖c p‖)
    nlinarith
  · have h1 := hnoDom p₀
    nlinarith

/-- Quantitative upper bound: if `∑'_p ‖c p‖² = 1` and every mode has `‖c p‖² ≤ η`, then
`∑'_p ‖c p‖⁴ ≤ η`. -/
theorem tsum_norm_pow_four_le_of_le {c : Nat.Primes → ℂ} {η : ℝ}
    (hc : Summable (fun p : Nat.Primes => ‖c p‖ ^ 2))
    (hnorm : ∑' p : Nat.Primes, ‖c p‖ ^ 2 = 1)
    (hη : ∀ p : Nat.Primes, ‖c p‖ ^ 2 ≤ η) :
    ∑' p : Nat.Primes, ‖c p‖ ^ 4 ≤ η := by
  have hc4 : Summable (fun p : Nat.Primes => ‖c p‖ ^ 4) := by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun p => ?_) (hc.mul_left η)
    have h0 := sq_nonneg (‖c p‖)
    nlinarith [hη p]
  calc ∑' p : Nat.Primes, ‖c p‖ ^ 4
      ≤ ∑' p : Nat.Primes, η * ‖c p‖ ^ 2 :=
        Summable.tsum_le_tsum (fun p => by nlinarith [sq_nonneg (‖c p‖), hη p]) hc4 (hc.mul_left η)
    _ = η * ∑' p : Nat.Primes, ‖c p‖ ^ 2 := tsum_mul_left
    _ = η := by rw [hnorm, mul_one]

/-- Equal-weight Cesàro limit: for `P ≥ 2`, the Cesàro mean of `‖equalCutAmp P t‖²` equals
`1 / π(P)`, which tends to `0` as `P → ∞`. -/
theorem equalCutAmp_cesaro_mean {P : ℕ} (hP : 0 < Nat.primeCounting P) :
    Tendsto (fun T => timeAvg (fun t => ‖equalCutAmp P t‖ ^ 2) T)
      atTop (𝓝 ((Nat.primeCounting P : ℝ)⁻¹)) := by
  let w : Nat.Primes → ℂ := fun p => ((‖equalWeights (primeFinset P) p‖ ^ 2 : ℝ) : ℂ)
  have h := finite_cesaro_parseval (primeFinset P) w
  have hsum : ∑ p ∈ primeFinset P, ‖w p‖ ^ 2 = (Nat.primeCounting P : ℝ)⁻¹ := by
    have hcard : (primeFinset P).card = Nat.primeCounting P := card_primeFinset P
    have hterm : ∀ p ∈ primeFinset P, ‖w p‖ ^ 2 = ((Nat.primeCounting P : ℝ)⁻¹) ^ 2 := by
      intro p hp
      simp only [w, equalWeights_norm_sq hp, hcard, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, hcard, nsmul_eq_mul]
    have hne : (Nat.primeCounting P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hP.ne'
    field_simp [hne]
  simpa only [equalCutAmp, finiteCutAmp, w, hsum] using h

/-- **THEOREM (Parts 3 & 4 combined — reversible conserved whole vs cut Cesàro drop).**
For any normalized square-summable family `c : Nat.Primes → ℂ` with no single dominant mode:
1. the whole evolution is reversible (`wholeState (wholeState c t) (-t) = c`);
2. the whole energy is identically conserved (`∑'_p ‖wholeState c t p‖² = 1` for all `t`);
3. the cut begins at full survival energy (`‖infCutAmp c 0‖² = 1`);
4. the cut's Cesàro mean survival energy converges to `∑'_p ‖c p‖⁴ < 1`. -/
theorem whole_conserved_cut_drops {c : Nat.Primes → ℂ}
    (hc : Summable (fun p : Nat.Primes => ‖c p‖ ^ 2))
    (hnorm : ∑' p : Nat.Primes, ‖c p‖ ^ 2 = 1)
    (hnoDom : ∀ p : Nat.Primes, ‖c p‖ ^ 2 < 1) :
    (∀ t : ℝ, wholeState (wholeState c t) (-t) = c) ∧
    (∀ t : ℝ, ∑' p : Nat.Primes, ‖wholeState c t p‖ ^ 2 = 1) ∧
    ‖infCutAmp c 0‖ ^ 2 = 1 ∧
    Tendsto (fun T => timeAvg (fun t => ‖infCutAmp c t‖ ^ 2) T)
      atTop (𝓝 (∑' p : Nat.Primes, ‖c p‖ ^ 4)) ∧
    ∑' p : Nat.Primes, ‖c p‖ ^ 4 < 1 := by
  refine ⟨fun t => (wholeState_reversible c t).1,
    fun t => (wholeState_energy_conserved c t).trans hnorm, ?_,
    infCutAmp_cesaro_mean hc, tsum_norm_pow_four_lt_one hc hnorm hnoDom⟩
  have h0 : infCutAmp c 0 = 1 := by
    simp only [infCutAmp, primeMode_zero, mul_one]
    rw [← Complex.ofReal_tsum, hnorm, Complex.ofReal_one]
  rw [h0, norm_one, one_pow]

/-! ## Part 5: Wiring to `TimeFromReversibleWhole.arrow_at_the_cut` -/

/-- Discrete-time sampling of the reversible prime-torus flow at step `τ : ℝ`, viewed as a
`TimeFromReversibleWhole.ReversibleWhole PrimeTorus`. -/
def primeBathWhole (τ : ℝ) : ReversibleWhole PrimeTorus where
  T := Equiv.addRight (primeFlow τ)

/-- One complete cycle of prime oscillator `2`: `τ₂ = 2π / log 2`. -/
def primeStep2 : ℝ := 2 * Real.pi / Real.log 2

export CombinationTones (primeThree)

/-- The shared prime is definitionally the same element used in the alignment cut. -/
theorem primeThree_eq : primeThree = (⟨3, Nat.prime_three⟩ : Nat.Primes) := rfl

/-- At step `τ₂ = 2π / log 2`, prime clock `3` advances by an angle of infinite order in
`AddCircle (2π)`, because `log 3 / log 2` is irrational. -/
lemma primeThreePhase_infiniteOrder {n : ℕ} (hn : n ≠ 0) :
    n • primeFlow primeStep2 primeThree ≠ (0 : Phase) := by
  intro hzero
  rw [primeFlow, ← AddCircle.coe_nsmul, AddCircle.coe_eq_zero_iff] at hzero
  obtain ⟨m, hm⟩ := hzero
  have hlog2 : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos one_lt_two).ne'
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
  have heq : (n : ℝ) * Real.log (3 : ℝ) = (m : ℝ) * Real.log (2 : ℝ) := by
    simp only [primeStep2, primeThree, nsmul_eq_mul, zsmul_eq_mul] at hm
    have h' := congrArg (· * Real.log 2) hm
    dsimp at h'
    field_simp [hlog2, h2pi] at h'
    linarith
  let f : Fin 2 → ℕ := ![2, 3]
  let k : Fin 2 → ℤ := ![-m, (n : ℤ)]
  have hf_inj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [f]
  have hf_prime : ∀ i ∈ (Finset.univ : Finset (Fin 2)), (f i).Prime := by
    intro i _
    fin_cases i
    · exact Nat.prime_two
    · exact Nat.prime_three
  have hcomb : ∑ i ∈ (Finset.univ : Finset (Fin 2)), (k i : ℝ) * Real.log (f i : ℝ) = 0 := by
    simp only [Fin.sum_univ_two, f, k, Matrix.cons_val_zero, Matrix.cons_val_one,
      Int.cast_neg, Int.cast_natCast, Nat.cast_ofNat]
    linarith
  exact primeCombination_ne_zero f hf_inj Finset.univ hf_prime k
    ⟨1, Finset.mem_univ 1, by simp [k, hn]⟩ hcomb

/-- Binary alignment cut on `PrimeTorus`: detects exact phase alignment of prime clock `3`
at each Poincaré-section tick of prime clock `2`, folding observations into finite memory `M`. -/
def primeAlignmentCut {M : Type*} [Fintype M] (u : M → Bool → M) :
    FiniteCut PrimeTorus Bool M where
  obs θ := decide (θ primeThree = 0)
  u := u

/-- **THEOREM (Part 5, prime-log incommensurability discharges `RichHistory`).**
At the Poincaré section `τ₂ = 2π / log 2`, the binary alignment cut on prime `3` realizes at
least `t` distinct length-`t` histories (one-hot histories), hence satisfies
`TimeFromReversibleWhole.RichHistory`. -/
theorem primeAlignmentCut_richHistory {M : Type*} [Fintype M] (u : M → Bool → M) :
    RichHistory (primeBathWhole primeStep2) (primeAlignmentCut u) := by
  refine ⟨fun t => Set.toFinite _, fun N => ?_⟩
  refine ⟨N + 1, ?_⟩
  set δ : Phase := primeFlow primeStep2 primeThree
  -- Construct `N + 1` initial states realizing the `N + 1` one-hot length-`(N + 1)` histories.
  let state (k : Fin (N + 1)) : PrimeTorus :=
    fun p => if p = primeThree then -(k.val • δ) else 0
  let hvec (k : Fin (N + 1)) : Fin (N + 1) → Bool :=
    history (primeBathWhole primeStep2) (primeAlignmentCut u) (N + 1) (state k)
  have hiter : ∀ (n : ℕ) (θ : PrimeTorus),
      (primeBathWhole primeStep2).T^[n] θ = θ + n • primeFlow primeStep2 := by
    intro n θ
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, succ_nsmul, ← add_assoc]
      rfl
  have hval : ∀ (k i : Fin (N + 1)), hvec k i = decide (i = k) := by
    intro k i
    simp only [hvec, history, primeAlignmentCut, hiter, Pi.add_apply, Pi.smul_apply, state,
      ite_true]
    have hiff : -(k.val • δ) + i.val • δ = 0 ↔ i = k := by
      constructor
      · intro h
        by_contra hik
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hik) with hlt | hgt
        · have hdiff : (k.val - i.val) • δ = 0 := by
            have hk : k.val = (k.val - i.val) + i.val := (Nat.sub_add_cancel hlt.le).symm
            rw [hk, add_nsmul, neg_add, add_assoc, neg_add_cancel, add_zero, neg_eq_zero] at h
            exact h
          exact primeThreePhase_infiniteOrder (by omega) hdiff
        · have hdiff : (i.val - k.val) • δ = 0 := by
            have hi : i.val = (i.val - k.val) + k.val := (Nat.sub_add_cancel hgt.le).symm
            rw [hi, add_nsmul, add_comm ((i.val - k.val) • δ), ← add_assoc, neg_add_cancel,
              zero_add] at h
            exact h
          exact primeThreePhase_infiniteOrder (by omega) hdiff
      · rintro rfl
        exact neg_add_cancel _
    change decide (-(k.val • δ) + i.val • δ = 0) = decide (i = k)
    simp [hiff]
  have hinj : Function.Injective hvec := by
    intro k₁ k₂ h
    have h1 := congrFun h k₁
    rw [hval, hval] at h1
    simp at h1
    exact h1
  have hsub : Set.range hvec ⊆ realizedHistories (primeBathWhole primeStep2) (primeAlignmentCut u) (N + 1) := by
    rintro _ ⟨k, rfl⟩
    exact ⟨state k, rfl⟩
  have hcard : N + 1 ≤ histCount (primeBathWhole primeStep2) (primeAlignmentCut u) (N + 1) := by
    rw [histCount]
    calc N + 1 = Fintype.card (Fin (N + 1)) := (Fintype.card_fin (N + 1)).symm
      _ = (Set.range hvec).ncard := by
          rw [Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card]
      _ ≤ (realizedHistories (primeBathWhole primeStep2) (primeAlignmentCut u) (N + 1)).ncard :=
          Set.ncard_le_ncard hsub (Set.toFinite _)
  omega

/-- **THEOREM (Part 5, forced erasure on the reversible prime bath).**
Every finite-memory cut reading the prime-3 alignment along the reversible prime-2 Poincaré
section is forced to merge distinct histories and lose invertibility of its record and update
maps. -/
theorem primeBath_forced_erasure {M : Type*} [Fintype M] [Nonempty M]
    (u : M → Bool → M) (m₀ : M) :
    (∃ t₀ : ℕ, ∀ t ≥ t₀,
      ¬ Set.InjOn (foldHistory (primeAlignmentCut u) m₀)
          (realizedHistories (primeBathWhole primeStep2) (primeAlignmentCut u) t) ∧
      ¬ Function.Injective (recordAt (primeBathWhole primeStep2) (primeAlignmentCut u) m₀ t)) ∧
    (¬ Function.Injective (Function.uncurry (primeAlignmentCut u).u) ∧
      (¬ ∃ inv : M → M × Bool, Function.LeftInverse inv (Function.uncurry (primeAlignmentCut u).u))) := by
  have h := forced_erasure (primeBathWhole primeStep2) (primeAlignmentCut u) m₀
    (primeAlignmentCut_richHistory u)
  exact ⟨h.1, h.2.2.1, h.2.2.2.1⟩

/-- **THEOREM (Part 5, composition with `TimeFromReversibleWhole.arrow_at_the_cut`).**
For any finite-memory alignment cut on the reversible prime-torus bath and any compatible
`CutThermodynamicBridge`, the full arrow-at-the-cut package holds: monotone unbounded cut time,
registered clock, unbounded Landauer heat floor, globally two-sided invertible whole, and
irreversible cut update and record maps. -/
theorem primeBath_arrow_at_the_cut {M Cell : Type*} [Fintype M] [Nonempty M]
    [DecidableEq Cell] [Fintype Cell] {bath : Landauer.ThermalBath}
    (u : M → Bool → M) (m₀ : M)
    (bridge : CutThermodynamicBridge (primeBathWhole primeStep2) (primeAlignmentCut u) Cell bath) :
    (cutTime (primeBathWhole primeStep2) (primeAlignmentCut u) 0 = 0 ∧
      (∀ t : ℕ, 0 ≤ cutTime (primeBathWhole primeStep2) (primeAlignmentCut u) t) ∧
      Monotone (cutTime (primeBathWhole primeStep2) (primeAlignmentCut u))) ∧
    (∃ clock : Metatime.RegisteredClock,
      (∀ t : ℕ, clock.work (t : ℝ) = cutTime (primeBathWhole primeStep2) (primeAlignmentCut u) t) ∧
      Monotone clock.count ∧
      (∀ N : ℕ, ∃ t : ℕ, N < clock.count (t : ℝ))) ∧
    ((∀ B : ℝ, ∃ t : ℕ, B < cutTime (primeBathWhole primeStep2) (primeAlignmentCut u) t) ∧
      Tendsto (cutTime (primeBathWhole primeStep2) (primeAlignmentCut u)) atTop atTop) ∧
    ((∀ t : ℕ, bath.kT * Real.log 2 * cutTime (primeBathWhole primeStep2) (primeAlignmentCut u) t ≤
        (bridge.run t).totalHeat) ∧
      (∀ Q : ℝ, ∃ t : ℕ, Q < (bridge.run t).totalHeat)) ∧
    ((∀ t : ℕ,
        Function.LeftInverse ((primeBathWhole primeStep2).T.symm^[t])
          ((primeBathWhole primeStep2).T^[t]) ∧
        Function.RightInverse ((primeBathWhole primeStep2).T.symm^[t])
          ((primeBathWhole primeStep2).T^[t])) ∧
      (¬ ∃ g : M → M × Bool, Function.LeftInverse g (Function.uncurry (primeAlignmentCut u).u)) ∧
      (∃ t₀ : ℕ, ∀ t ≥ t₀,
        (¬ ∃ g : M → PrimeTorus,
          Function.LeftInverse g (recordAt (primeBathWhole primeStep2) (primeAlignmentCut u) m₀ t)) ∧
        (¬ ∃ g : M → realizedHistories (primeBathWhole primeStep2) (primeAlignmentCut u) t,
          Function.LeftInverse g
            (fun h : realizedHistories (primeBathWhole primeStep2) (primeAlignmentCut u) t =>
              foldHistory (primeAlignmentCut u) m₀ h.1)))) :=
  arrow_at_the_cut (primeBathWhole primeStep2) (primeAlignmentCut u) m₀
    (primeAlignmentCut_richHistory u) bridge

/-! ## Part 6: Time symmetry of the cut leak -/

/-- The infinite-bath cut amplitude at `-t` is the complex conjugate of the amplitude at `t`
(real weights `|c_p|²`). -/
theorem infCutAmp_neg {c : Nat.Primes → ℂ}
    (hc : Summable (fun p : Nat.Primes => ‖c p‖ ^ 2)) (t : ℝ) :
    infCutAmp c (-t) = star (infCutAmp c t) := by
  unfold infCutAmp
  have hsum : Summable (fun p : Nat.Primes => ((‖c p‖ ^ 2 : ℝ) : ℂ) * primeMode p t) :=
    Summable.of_norm (by simpa [norm_mul, norm_primeMode] using hc)
  have hterm : ∀ p : Nat.Primes,
      ((‖c p‖ ^ 2 : ℝ) : ℂ) * primeMode p (-t) =
        star (((‖c p‖ ^ 2 : ℝ) : ℂ) * primeMode p t) := by
    intro p
    have hmode : star (primeMode p t) = primeMode p (-t) := by
      rw [star_primeMode]
      unfold primeMode
      push_cast
      ring
    rw [← hmode, star_mul']
    simp [Complex.conj_ofReal]
  calc ∑' p : Nat.Primes, ((‖c p‖ ^ 2 : ℝ) : ℂ) * primeMode p (-t)
      = ∑' p : Nat.Primes, star (((‖c p‖ ^ 2 : ℝ) : ℂ) * primeMode p t) := tsum_congr hterm
    _ = star (∑' p : Nat.Primes, ((‖c p‖ ^ 2 : ℝ) : ℂ) * primeMode p t) := tsum_star.symm

/-- Cut survival energy is an even function of time (in particular for real coefficient weights). -/
theorem infCutAmp_survival_energy_even {c : Nat.Primes → ℂ}
    (hc : Summable (fun p : Nat.Primes => ‖c p‖ ^ 2)) (t : ℝ) :
    ‖infCutAmp c (-t)‖ ^ 2 = ‖infCutAmp c t‖ ^ 2 := by
  rw [infCutAmp_neg hc, norm_star]

lemma continuous_infCutAmp_sq_norm {c : Nat.Primes → ℂ}
    (hc : Summable (fun p : Nat.Primes => ‖c p‖ ^ 2)) :
    Continuous (fun t => ‖infCutAmp c t‖ ^ 2) :=
  ((infCutAmp_isBohrAlmostPeriodic hc).continuous.norm).pow 2

/-- **DEFINITION.** Cesàro mean of a reading on the past interval `[-T, 0]`. -/
noncomputable def timeAvgNeg (f : ℝ → ℝ) (T : ℝ) : ℝ :=
  T⁻¹ * ∫ t in (-T)..(0 : ℝ), f t

private lemma intervalIntegral_on_neg_eq_forward_of_even (f : ℝ → ℝ) {T : ℝ} (hT : 0 < T)
    (heven : ∀ t, f (-t) = f t) (hf : Continuous f) :
    ∫ t in (-T)..(0 : ℝ), f t = ∫ t in (0:ℝ)..T, f t := by
  have hf' : Continuous (fun u : ℝ => f (-u)) := hf.comp continuous_neg
  have hf_comp_int : IntervalIntegrable (fun u : ℝ => f (-u)) volume 0 T :=
    hf'.intervalIntegrable _ _
  calc ∫ t in (-T)..(0 : ℝ), f t
      = ∫ u in (0:ℝ)..T, f (-u) := by
        simpa using
          (intervalIntegral.integral_comp_neg (a := 0) (b := T) (f := f) hf_comp_int).symm
    _ = ∫ u in (0:ℝ)..T, f u :=
        intervalIntegral.integral_congr (fun u _ => heven u)

/-- Past and future Cesàro means of cut survival energy agree. -/
theorem infCutAmp_neg_interval_cesaro_eq {c : Nat.Primes → ℂ}
    (hc : Summable (fun p : Nat.Primes => ‖c p‖ ^ 2)) {T : ℝ} (hT : 0 < T) :
    timeAvgNeg (fun t => ‖infCutAmp c t‖ ^ 2) T =
      timeAvg (fun t => ‖infCutAmp c t‖ ^ 2) T := by
  dsimp only [timeAvgNeg, timeAvg]
  rw [intervalIntegral_on_neg_eq_forward_of_even _ hT (fun t => infCutAmp_survival_energy_even hc t)
      (continuous_infCutAmp_sq_norm hc), smul_eq_mul]

/-- **THEOREM (Part 6, backward-interval Cesàro mean).**
The Cesàro mean of `‖infCutAmp c t‖²` over `[-T, 0]` tends to `∑'_p ‖c_p‖⁴`. -/
theorem infCutAmp_cesaro_mean_neg_interval {c : Nat.Primes → ℂ}
    (hc : Summable (fun p : Nat.Primes => ‖c p‖ ^ 2)) :
    Tendsto (fun T => timeAvgNeg (fun t => ‖infCutAmp c t‖ ^ 2) T)
      atTop (𝓝 (∑' p : Nat.Primes, ‖c p‖ ^ 4)) := by
  have h := infCutAmp_cesaro_mean hc
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with T hT
  rw [infCutAmp_neg_interval_cesaro_eq hc (T := T) (by linarith)]

/-- **THEOREM (Part 6, bidirectional Cesàro drop).**
Same normalized no-dominant-mode package as `whole_conserved_cut_drops`, with the backward-interval
Cesàro mean of cut survival energy tending to `∑'_p ‖c_p‖⁴ < 1`. -/
theorem whole_conserved_cut_drops_bidirectional {c : Nat.Primes → ℂ}
    (hc : Summable (fun p : Nat.Primes => ‖c p‖ ^ 2))
    (hnorm : ∑' p : Nat.Primes, ‖c p‖ ^ 2 = 1)
    (hnoDom : ∀ p : Nat.Primes, ‖c p‖ ^ 2 < 1) :
    (∀ t : ℝ, wholeState (wholeState c t) (-t) = c) ∧
    (∀ t : ℝ, ∑' p : Nat.Primes, ‖wholeState c t p‖ ^ 2 = 1) ∧
    ‖infCutAmp c 0‖ ^ 2 = 1 ∧
    Tendsto (fun T => timeAvg (fun t => ‖infCutAmp c t‖ ^ 2) T)
      atTop (𝓝 (∑' p : Nat.Primes, ‖c p‖ ^ 4)) ∧
    Tendsto (fun T => timeAvgNeg (fun t => ‖infCutAmp c t‖ ^ 2) T)
      atTop (𝓝 (∑' p : Nat.Primes, ‖c p‖ ^ 4)) ∧
    ∑' p : Nat.Primes, ‖c p‖ ^ 4 < 1 := by
  rcases whole_conserved_cut_drops hc hnorm hnoDom with ⟨hrev, hwhole, hinit, hces, hdrop⟩
  exact ⟨hrev, hwhole, hinit, hces, infCutAmp_cesaro_mean_neg_interval hc, hdrop⟩

/-! ## Part 7: Record anchoring -/

open SteadyRegistrar

/-- A completed write of a physical cell in the cut thermodynamic registrar at step `t₀`. -/
def WrittenCellAt {Omega O M Cell : Type*} [Fintype M]
    {bath : Landauer.ThermalBath} [DecidableEq Cell] [Fintype Cell]
    (W : ReversibleWhole Omega) (C : FiniteCut Omega O M)
    (bridge : CutThermodynamicBridge W C Cell bath) (t₀ : ℕ) : Prop :=
  0 < writes (bridge.run t₀).ops

/-- Cut time elapsed since the registration step `t₀`. -/
noncomputable def cutTimeSince {Omega O M : Type*} [Fintype M]
    (W : ReversibleWhole Omega) (C : FiniteCut Omega O M) (t₀ t : ℕ) : ℝ :=
  cutTime W C t - cutTime W C t₀

/-- **COROLLARY (Part 7, record anchoring at step `t₀`).**
Assume a prime-bath `arrow_at_the_cut` bridge and a completed cell write at `t₀`. The bath leak is
time-symmetric (`infCutAmp_survival_energy_even`), while the cut arrow is anchored at `t₀`: cut
time is monotone away from the registration step, diverges along the record clock, and the cut
record cannot be inverted after forced erasure even though `primeBathWhole` is globally two-sided
reversible. -/
theorem primeBath_record_anchoring_corollary {M Cell : Type*} [Fintype M] [Nonempty M]
    [DecidableEq Cell] [Fintype Cell] {bath : Landauer.ThermalBath}
    (u : M → Bool → M) (m₀ : M)
    (bridge : CutThermodynamicBridge (primeBathWhole primeStep2) (primeAlignmentCut u) Cell bath)
    (t₀ : ℕ) (hWritten : WrittenCellAt (primeBathWhole primeStep2) (primeAlignmentCut u) bridge t₀)
    {c : Nat.Primes → ℂ} :
    (Monotone (cutTime (primeBathWhole primeStep2) (primeAlignmentCut u))) ∧
    (∀ t₁ t₂, t₀ ≤ t₁ → t₁ ≤ t₂ →
      cutTimeSince (primeBathWhole primeStep2) (primeAlignmentCut u) t₀ t₁ ≤
        cutTimeSince (primeBathWhole primeStep2) (primeAlignmentCut u) t₀ t₂) ∧
    (∀ B : ℝ, ∃ t : ℕ, B < cutTime (primeBathWhole primeStep2) (primeAlignmentCut u) t) ∧
    (Summable (fun p : Nat.Primes => ‖c p‖ ^ 2) →
      ∀ t : ℝ, ‖infCutAmp c (-t)‖ ^ 2 = ‖infCutAmp c t‖ ^ 2) ∧
    (¬ ∃ g : M → M × Bool, Function.LeftInverse g (Function.uncurry (primeAlignmentCut u).u)) ∧
    (∃ tMerge ≥ t₀, ∀ t ≥ tMerge,
      (¬ ∃ g : M → PrimeTorus,
        Function.LeftInverse g
          (recordAt (primeBathWhole primeStep2) (primeAlignmentCut u) m₀ t)) ∧
      (¬ ∃ g : M → realizedHistories (primeBathWhole primeStep2) (primeAlignmentCut u) t,
        Function.LeftInverse g fun h =>
          foldHistory (primeAlignmentCut u) m₀ h.1)) := by
  have harrow := primeBath_arrow_at_the_cut u m₀ bridge
  have hmono := harrow.1.2.2
  have hunb := harrow.2.2.1.1
  have hnoU := harrow.2.2.2.2.2.1
  have ⟨tMerge₀, htMerge₀⟩ := harrow.2.2.2.2.2.2
  refine ⟨hmono, ?_, hunb, fun hc t => infCutAmp_survival_energy_even hc t, hnoU,
    ⟨max tMerge₀ t₀, le_max_right tMerge₀ t₀, fun t ht =>
      htMerge₀ t (le_trans (le_max_left tMerge₀ t₀) ht)⟩⟩
  · intro t₁ t₂ ht₁ ht₂
    unfold cutTimeSince
    linarith [hmono ht₁, hmono ht₂]

#print axioms finiteCutAmp_returns_relatively_dense
#print axioms finiteCutAmp_recurrence
#print axioms finiteTorus_poincare_recurrence
#print axioms finiteCutAmp_isBohrAlmostPeriodic
#print axioms infCutAmp_isBohrAlmostPeriodic
#print axioms equalCutAmp_eq_one_iff
#print axioms equalCutAmp_norm_eq_one_iff
#print axioms primeCounting_two_pow_ge
#print axioms log_le_primeCounting_add_one_mul_log_two
#print axioms tendsto_exp_primeCounting_div_log
#print axioms equalCutAmp_wait_lower_bound
#print axioms equalCutAmp_wait_lower_bound_tendsto_atTop
#print axioms equalCutAmp_no_uniform_wait_bound
#print axioms phaseBox_wait_lower_bound
#print axioms phaseBox_wait_lower_bound_tendsto_atTop
#print axioms torus_early_alignment_measure_le
#print axioms torus_early_alignment_measure_tendsto_zero
#print axioms wholeState_reversible
#print axioms wholeState_norm_sq_eq
#print axioms wholeState_finite_energy_conserved
#print axioms wholeState_energy_conserved
#print axioms finite_cesaro_parseval
#print axioms tsum_cesaro_parseval
#print axioms infCutAmp_cesaro_mean
#print axioms tsum_norm_pow_four_lt_one
#print axioms tsum_norm_pow_four_le_of_le
#print axioms equalCutAmp_cesaro_mean
#print axioms whole_conserved_cut_drops
#print axioms primeAlignmentCut_richHistory
#print axioms primeBath_forced_erasure
#print axioms primeBath_arrow_at_the_cut
#print axioms infCutAmp_neg
#print axioms infCutAmp_survival_energy_even
#print axioms infCutAmp_neg_interval_cesaro_eq
#print axioms infCutAmp_cesaro_mean_neg_interval
#print axioms whole_conserved_cut_drops_bidirectional
#print axioms primeBath_record_anchoring_corollary

end

end Unification.PrimeBathArrow

#print axioms Unification.PrimeBathArrow.primeThree_eq
