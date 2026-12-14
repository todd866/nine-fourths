import Unification.Hurwitz
import Mathlib.Algebra.Order.Positive.Field
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Dynamics.Ergodic.Conservative
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.NumberTheory.Transcendental.Liouville.LiouvilleWith
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Recurrence and arithmetic locks

For a conservative map, the basin outside a closed target is null in a second-countable
metric space with measurable opens. Rational approximation bounds constrain lock denominators.

**CONJECTURE**. Consider the standard map on the cylinder with angle x modulo 1 and real
momentum y. One step sets y′ = y + K sin(2πx)/(2π) and x′ = x + y′ modulo 1.
As K increases from zero, we conjecture that the invariant circle of rotation number φ − 1
persists at least as far as that of any other irrational rotation number. The theorems
below give arithmetic bounds for a fixed frequency. Persistence for this map remains open here.
-/

namespace Unification.ReversibleSurvival

open Filter Function MeasureTheory Set
open scoped Topology goldenRatio

/-- **THEOREM**. A forward-invariant measurable set loses zero measure under a reversible
measure-preserving step on a finite measure space. -/
theorem measure_sdiff_image_eq_zero {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    (T : X ≃ᵐ X) (hT : MeasurePreserving T μ μ) {U : Set X} (hU : MeasurableSet U)
    (hsub : T '' U ⊆ U) : μ (U \ T '' U) = 0 := by
  have heq := hT.measure_preimage_equiv (T '' U)
  rw [T.injective.preimage_image] at heq
  rw [measure_sdiff hsub ((T.measurableSet_image.mpr hU).nullMeasurableSet)
    (measure_ne_top _ _), ← heq, tsub_self]

@[deprecated measure_sdiff_image_eq_zero (since := "2026-12-11")]
alias no_attractor := measure_sdiff_image_eq_zero

/-- **THEOREM**. Under a measure-preserving map on a finite measure space, almost every
point of a measurable set returns to that set at arbitrarily large times. -/
theorem recurrence {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {T : X → X} (hT : MeasurePreserving T μ μ) {U : Set X} (hU : MeasurableSet U) :
    ∀ᵐ x ∂μ, x ∈ U → ∃ᶠ n in atTop, T^[n] x ∈ U :=
  hT.conservative.ae_mem_imp_frequently_image_mem hU.nullMeasurableSet

/-- Points whose orbit distance to the target tends to zero. Extended distance gives the
empty target an empty basin as well. -/
def basin {X : Type*} [MetricSpace X] (T : X → X) (A : Set X) : Set X :=
  {x | Tendsto (fun n : ℕ => Metric.infEDist (T^[n] x) A) atTop (𝓝 0)}

/-- **THEOREM**. For a conservative map on a second-countable metric space with measurable
open sets, the part of a closed target's basin outside the target has measure zero.
On the infinite-area plane, the reversible map `(x,y) ↦ (x/2,2y)` preserves area yet
attracts every point to the y-axis. -/
theorem no_attracting_basin {X : Type*} [MetricSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} {T : X → X}
    (hT : Conservative T μ) {A : Set X} (hA : IsClosed A) : μ (basin T A \ A) = 0 := by
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [hT.ae_frequently_mem_of_mem_nhds] with x hx
  rintro ⟨hbasin, hout⟩
  obtain ⟨s, hs, hlim⟩ := (mapClusterPt_iff_frequently.mpr hx).tendsto_subseq
  apply hout
  apply (Metric.mem_iff_infEDist_zero_of_closed hA).mpr
  exact tendsto_nhds_unique (Metric.continuous_infEDist.continuousAt.tendsto.comp hlim)
    (hbasin.comp hs.tendsto_atTop)

/-- **THEOREM**. For a conservative map on a second-countable metric space with measurable
open sets, a closed forward-invariant target agrees almost everywhere with its basin. -/
theorem basin_ae_eq_of_invariant {X : Type*} [MetricSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} {T : X → X}
    (hT : Conservative T μ) {A : Set X} (hA : IsClosed A) (hinv : MapsTo T A A) :
    basin T A =ᵐ[μ] A := by
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp (no_attracting_basin hT hA)] with x hx
  refine ⟨fun h => by_contra fun hn => hx ⟨h, hn⟩, fun h => ?_⟩
  exact tendsto_const_nhds.congr fun n => (Metric.infEDist_zero_of_mem (hinv.iterate n h)).symm

/-- **THEOREM**. The return times at every starting point are precisely the multiples of
the reduced denominator. The forward orbit of zero consists of the fractions k/q, 0 ≤ k < q. -/
theorem rational_lock_closes (p : ℤ) {q : ℕ} (hq : 0 < q) (hp : p.natAbs.Coprime q) :
    let δ : AddCircle (1 : ℝ) := ↑((p : ℝ) / q)
    (∀ x n, (· + δ)^[n] x = x ↔ q ∣ n) ∧
    range (fun n : ℕ => (· + δ)^[n] 0) =
      range (fun k : Fin q => (↑((k.val : ℝ) / q) : AddCircle (1 : ℝ))) := by
  intro δ
  have hord : addOrderOf δ = q := by
    simpa [δ] using AddCircle.addOrderOf_div_of_gcd_eq_one' (p := (1 : ℝ)) hq hp
  refine ⟨fun x n => ?_, ?_⟩
  · simp [← hord, addOrderOf_dvd_iff_nsmul_eq_zero]
  let g : AddCircle (1 : ℝ) := ↑((1 : ℝ) / q)
  have hg : addOrderOf g = q := AddCircle.addOrderOf_period_div hq
  have grid (k : ℕ) : (↑((k : ℝ) / q) : AddCircle (1 : ℝ)) = k • g := by
    simpa [g] using (AddCircle.natCast_div_mul_eq_nsmul (p := (1 : ℝ)) (q := q) 1 k)
  obtain ⟨a, _, ha, hδ⟩ := (AddCircle.addOrderOf_eq_pos_iff hq).mp hord
  rw [mul_one, grid] at hδ
  obtain ⟨b, hb⟩ := exists_nsmul_eq_self_of_coprime (x := g)
    (show Nat.Coprime a (addOrderOf g) by rwa [hg])
  rw [hδ] at hb
  ext y
  constructor
  · rintro ⟨n, rfl⟩
    have hz : q • (n • δ) = 0 := by
      rw [smul_comm, ← hord, addOrderOf_nsmul_eq_zero, smul_zero]
    obtain ⟨k, hk, heq⟩ := (AddCircle.nsmul_eq_zero_iff hq).mp hz
    exact ⟨⟨k, hk⟩, by simpa using heq⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k.val * b, by simp [grid, mul_smul, hb]⟩

/-- A positive-denominator fraction within ε/q of the frequency. -/
def Locked (α ε : ℝ) (p q : ℤ) : Prop :=
  0 < q ∧ |α - (p : ℝ) / q| < ε / q

/-- Uniform Diophantine lower bound with coefficient c. -/
def BadlyApproximableWith (α c : ℝ) : Prop :=
  ∀ p q : ℤ, 0 < q → c / (q : ℝ) ^ 2 ≤ |α - (p : ℝ) / q|

/-- **THEOREM**. It suffices to know the lower bound at the fraction being tested. -/
private theorem bound_at_lock {α c ε : ℝ} {p q : ℤ} (hε : 0 < ε) (h : Locked α ε p q)
    (hl : c / (q : ℝ)^2 ≤ |α - (p : ℝ) / q|) : c / ε < q := by
  have hq : 0 < (q : ℝ) := by exact_mod_cast h.1
  have hlt := hl.trans_lt h.2
  field_simp at hlt
  exact (div_lt_iff₀ hε).mpr (by linarith)

/-- **THEOREM**. Suppose |α − p/q| ≥ c/q² for every integer p and every positive integer q.
For ε > 0, any lock |α − p/q| < ε/q with positive denominator satisfies q > c/ε. -/
theorem lock_denominator_bound {α c ε : ℝ} (hε : 0 < ε) (hbad : BadlyApproximableWith α c)
    {p q : ℤ} (h : Locked α ε p q) : c / ε < q :=
  bound_at_lock hε h (hbad p q h.1)

/-- **THEOREM**. The Farey lower bound gives a denominator bound at every golden lock. -/
theorem golden_lock_uniform {ε : ℝ} (hε : 0 < ε) {p q : ℤ} (h : Locked φ ε p q) :
    (1 / (1 + √5)) / ε < q := by
  apply lock_denominator_bound hε _ h
  intro a b hb
  rw [div_div]
  exact FareyLocks.goldenRatio_badly_approximable a b (by omega)

/-- **THEOREM**. For every c below the Hurwitz threshold, a single finite exceptional
set suffices for all tolerances ε. -/
theorem golden_lock_asymptotic {c : ℝ} (hc : c < 1 / √5) :
    ∃ E : Set (ℤ × ℤ), E.Finite ∧ ∀ p q : ℤ, (p, q) ∉ E →
      ∀ ε : ℝ, 0 < ε → Locked φ ε p q → c / ε < q := by
  by_cases hc0 : 0 < c
  · have h5 : 0 < √5 := by positivity
    have hA : √5 < 1 / c := (lt_div_iff₀ hc0).mpr (by linarith [(lt_div_iff₀ h5).mp hc])
    refine ⟨_, Hurwitz.hurwitz_sharp hA, ?_⟩
    intro p q hout ε hε hlock
    have hq : 0 < (q : ℝ) := by exact_mod_cast hlock.1
    have hl : c / (q : ℝ)^2 ≤ |φ - (p : ℝ) / q| := by
      apply le_of_not_gt
      intro hlt
      apply hout
      refine ⟨by have := hlock.1; omega, ?_⟩
      convert hlt using 1
      field_simp
    exact bound_at_lock hε hlock hl
  · exact ⟨∅, finite_empty, fun _ _ _ _ hε h =>
      (div_nonpos_of_nonpos_of_nonneg (le_of_not_gt hc0) hε.le).trans_lt
        (by exact_mod_cast h.1)⟩

/-- **THEOREM**. At 2/1 the golden ratio violates the uniform lower bound with c = 2/5,
even though this coefficient is strictly below the Hurwitz threshold. -/
theorem golden_uniform_counterexample :
    (2 : ℝ) / 5 < 1 / √5 ∧ ¬ BadlyApproximableWith φ (2 / 5) := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  have hp : 0 < √5 := by positivity
  constructor
  · apply (lt_div_iff₀ hp).mpr
    nlinarith
  · intro h
    have h2 := h 2 1 (by decide)
    norm_num [abs_of_neg (sub_neg.mpr Real.goldenRatio_lt_two), Real.goldenRatio] at h2
    nlinarith

/-- **THEOREM**. Every irrational admits infinitely many reduced approximants at the Hurwitz
threshold, and √5 is the supremum of admissible reciprocal coefficients. -/
theorem hurwitz_extremality :
    (∀ α : ℝ, Irrational α → (Hurwitz.goodApproximants α (√5)).Infinite) ∧
      sSup Hurwitz.hurwitzConstants = √5 :=
  ⟨Hurwitz.hurwitz, Hurwitz.hurwitz_constant_eq_sqrt5⟩

/-- **THEOREM**. A Liouville frequency has locks of any prescribed power accuracy
at arbitrarily large denominators. -/
theorem liouville_locks_cheaply {α : ℝ} (hα : Liouville α) {ε : ℝ} (hε : 0 < ε) (m : ℕ) :
    ∃ᶠ q : ℕ in atTop, ∃ p : ℤ, Locked α ε p q ∧ |α - (p : ℝ) / q| < 1 / (q : ℝ)^m := by
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  apply ((hα.frequently_exists_num (max m 2)).and_eventually
    (eventually_ge_atTop (max N 1))).mono
  rintro q ⟨⟨p, _, h⟩, hq⟩
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (le_max_right N 1).trans hq
  have hq0 : (0 : ℝ) < q := by linarith
  have herr (k : ℕ) (hk : k ≤ max m 2) : |α - (p : ℝ) / q| < 1 / (q : ℝ)^k :=
    h.trans_le (one_div_le_one_div_of_le (pow_pos hq0 _) (pow_le_pow_right₀ hq1 hk))
  refine ⟨p, ⟨by exact_mod_cast hq0, ?_⟩, herr m (le_max_left ..)⟩
  push_cast
  apply (herr 2 (le_max_right ..)).trans
  have hlarge := hN.trans_le (show (N : ℝ) ≤ q by exact_mod_cast (le_max_left N 1).trans hq)
  field_simp at hlarge ⊢
  linarith

/-- **THEOREM**. For the fixed translation x ↦ x + ω on the product of two unit circles,
every step has displacement ω and every iterate is an isometry. -/
theorem translation_constant_increment_and_isometry (ω : AddCircle (1 : ℝ) × AddCircle (1 : ℝ))
    (n : ℕ) :
    (∀ x, (· + ω)^[n+1] x - (· + ω)^[n] x = ω) ∧ Isometry (· + ω)^[n] := by
  constructor
  · intro x
    simp [add_assoc]
  · simpa only [add_right_iterate] using isometry_add_right (n • ω)

@[deprecated translation_constant_increment_and_isometry (since := "2026-12-11")]
alias uncoupled_any_ratio_persists := translation_constant_increment_and_isometry

/-- **THEOREM**. The coordinate at a prime of a positive natural is its factorization exponent. -/
private theorem prime_coordinate {r : ℕ} (hr : r.Prime) (n : ℕ) :
    padicValRat r (n : ℚ) = (n.factorization r : ℤ) := by
  rw [padicValRat.of_nat, Nat.factorization_def n hr]

/-- **THEOREM**. Coordinates 3 and 5 recover the two exponents. -/
private theorem composite_coordinates (m n : ℤ) :
    let x := (6 : ℚ)^m * 10^n
    padicValRat 3 x = m ∧ padicValRat 5 x = n := by
  have coord (r : ℕ) (hr : r.Prime) : padicValRat r ((6 : ℚ)^m * 10^n) =
      m * ((6 : ℕ).factorization r : ℤ) + n * ((10 : ℕ).factorization r : ℤ) := by
    let : Fact r.Prime := ⟨hr⟩
    rw [padicValRat.mul (by positivity) (by positivity), padicValRat.zpow, padicValRat.zpow]
    exact congrArg₂ (fun u v : ℤ => m * u + n * v) (prime_coordinate hr 6) (prime_coordinate hr 10)
  have h6 : (6 : ℕ).factorization = Nat.factorization 2 + Nat.factorization 3 :=
    Nat.factorization_mul (by decide : 2 ≠ 0) (by decide : 3 ≠ 0)
  have h10 : (10 : ℕ).factorization = Nat.factorization 2 + Nat.factorization 5 :=
    Nat.factorization_mul (by decide : 2 ≠ 0) (by decide : 5 ≠ 0)
  constructor
  · rw [coord 3 (by decide), h6, h10]
    norm_num [Nat.prime_two.factorization, Nat.prime_three.factorization,
      (by decide : Nat.Prime 5).factorization, Finsupp.single_apply]
  · rw [coord 5 (by decide), h6, h10]
    norm_num [Nat.prime_two.factorization, Nat.prime_three.factorization,
      (by decide : Nat.Prime 5).factorization, Finsupp.single_apply]

/-- **THEOREM**. The positive-rational subgroup generated by 6 and 10 has two
rationally independent generator logarithms and contains no prime.
**BRIDGE**. On the positive integers, a completely additive rate is determined by its
values at primes. If it is also monotone there, `Unification.PrimeRateForced.record_forced_log`
gives a constant c ≥ 0 such that E n = c * log n for every positive integer n. -/
theorem composite_basis :
    LinearIndependent ℚ ![Real.log 6, Real.log 10] ∧
      ∀ (p : ℕ) (hp : p.Prime), (⟨(p : ℚ), by exact_mod_cast hp.pos⟩ : {x : ℚ // 0 < x}) ∉
        Subgroup.closure {⟨6, by decide⟩, ⟨10, by decide⟩} := by
  constructor
  · apply linearIndependent_fin2.mpr
    refine ⟨(Real.log_pos (by norm_num : (1 : ℝ) < 10)).ne', ?_⟩
    intro a ha
    change (a : ℝ) * Real.log 10 = Real.log 6 at ha
    rw [Rat.cast_def] at ha
    have hd : (a.den : ℝ) ≠ 0 := by exact_mod_cast a.den_nz
    field_simp at ha
    have he : (6 : ℝ)^(a.den : ℤ) * 10^(-a.num) = 1 := by
      refine Real.log_injOn_pos (show 0 < (6 : ℝ)^(a.den : ℤ) * 10^(-a.num) by positivity)
        (show (0 : ℝ) < 1 by norm_num) ?_
      change Real.log ((6 : ℝ) ^ (a.den : ℤ) * 10 ^ (-a.num)) = Real.log 1
      rw [Real.log_mul (by positivity) (by positivity), Real.log_zpow, Real.log_zpow, Real.log_one]
      push_cast
      linarith
    have he' : (6 : ℚ)^(a.den : ℤ) * 10^(-a.num) = 1 := by
      apply Rat.cast_injective (α := ℝ)
      push_cast
      exact he
    have h := (composite_coordinates (a.den : ℤ) (-a.num)).1
    rw [he', padicValRat.one] at h
    exact a.den_nz (by omega)
  · intro p hp h
    obtain ⟨m, n, hmn⟩ := Subgroup.mem_closure_pair.mp h
    have he : (6 : ℚ)^m * 10^n = p := congrArg Subtype.val hmn
    obtain ⟨hm, hn⟩ := composite_coordinates m n
    rw [he, prime_coordinate (by decide : Nat.Prime 3), hp.factorization] at hm
    rw [he, prime_coordinate (by decide : Nat.Prime 5), hp.factorization] at hn
    rw [Finsupp.single_apply] at hm hn
    rw [← hm, ← hn] at he
    by_cases h3 : p = 3
    · subst p
      norm_num at he
    by_cases h5 : p = 5
    · subst p
      norm_num at he
    simp [h3, h5] at he
    exact hp.ne_one (by exact_mod_cast he.symm)

#print axioms measure_sdiff_image_eq_zero
#print axioms recurrence
#print axioms no_attracting_basin
#print axioms basin_ae_eq_of_invariant
#print axioms rational_lock_closes
#print axioms lock_denominator_bound
#print axioms golden_lock_uniform
#print axioms golden_lock_asymptotic
#print axioms golden_uniform_counterexample
#print axioms hurwitz_extremality
#print axioms liouville_locks_cheaply
#print axioms translation_constant_increment_and_isometry
#print axioms composite_basis

end Unification.ReversibleSurvival

/-!
## REPORT

* At p/q = 2/1 the golden error is (3 − √5)/2 < 2/5 < 1/√5. For each c < 1/√5,
  the golden lock bound q > c/ε holds outside a finite set of pairs for every ε > 0.
  The uniform bound uses c = 1/(1 + √5). By `hurwitz_extremality`, every irrational
  has infinitely many reduced fractions p/q with absolute error below 1/(√5 q²).
* A closed target can contain points that leave and fail to converge in distance to the target.
  When two points with counting measure swap, the point in a singleton target returns every
  second step, yet the basin is empty.
  Conservativity suffices for the outer difference to be null. Forward invariance
  gives equality almost everywhere. Neither conclusion requires full support.
* Translating the first angle by a nonzero increment moves each vertical circle to
  another circle. Pairwise orbit distances and the two one-step increments are conserved.
  The standard map in the conjecture introduces a kick that depends on the angle.
-/
