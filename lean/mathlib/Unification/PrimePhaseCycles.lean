import Unification.Primes
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.RingTheory.Localization.Module

/-!
# Finite families of prime phases

The angular frequency of a prime mode is `Primes.modeEnergy p = log p`.
Unique factorization gives rational independence. In continuous time two
distinct modes cannot complete whole turns together at positive or negative
nonzero time. Their relative phase completes one turn at the reciprocal difference
of their frequencies in turns per unit time. At discrete sample times a finite
family comes within any specified tolerance of whole turns. The bound concerns a sufficient number of
samples and is independent of the Riemann hypothesis.
-/

namespace Unification.PrimePhaseCycles

open Primes
open scoped BigOperators

/-- The time-dependent factor of a prime Euler factor has the prime mode's angular frequency. -/
theorem prime_phase_factor (p : Nat.Primes) (t : ℝ) :
    (p.val : ℂ) ^ (-(t : ℂ) * Complex.I) =
      Complex.exp (-(t * modeEnergy p : ℝ) * Complex.I) := by
  have hp : (0 : ℝ) < p.val := by exact_mod_cast p.property.pos
  change ((p.val : ℝ) : ℂ) ^ _ = _
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hp.ne'), ← Complex.ofReal_log hp.le]
  unfold modeEnergy
  push_cast
  congr 1
  ring

/-- At the positive beat time the faster prime mode has gained one whole turn
on the slower mode, so their complex phase factors agree. -/
theorem pairwise_beat {p q : Nat.Primes} (hpq : p.val < q.val) :
    let T := 2 * Real.pi / (modeEnergy q - modeEnergy p)
    0 < T ∧ (p.val : ℂ) ^ (-(T : ℂ) * Complex.I) = (q.val : ℂ) ^ (-(T : ℂ) * Complex.I) := by
  dsimp only
  set T := 2 * Real.pi / (modeEnergy q - modeEnergy p)
  have hgap : 0 < modeEnergy q - modeEnergy p := sub_pos.mpr
    (Real.log_lt_log (by exact_mod_cast p.property.pos) (by exact_mod_cast hpq))
  refine ⟨div_pos (by positivity) hgap, ?_⟩
  have gain : T * (modeEnergy q - modeEnergy p) = 2 * Real.pi :=
    div_mul_cancel₀ _ hgap.ne'
  have hphase : -(T * modeEnergy p) - -(T * modeEnergy q) = 2 * Real.pi := by
    rw [← gain]; ring
  rw [prime_phase_factor, prime_phase_factor, Complex.exp_eq_exp_iff_exp_sub_eq_one, ← sub_mul]
  convert Complex.exp_two_pi_mul_I using 2
  congr 1
  exact_mod_cast hphase

private noncomputable def energyHom : PrimeSpace →+ ℝ where
  toFun := gasEnergy
  map_zero' := gasEnergy_zero
  map_add' := gasEnergy_add

/-- Unique factorization makes the total energy injective on occupation vectors. -/
theorem gasEnergy_injective : Function.Injective gasEnergy := by
  intro a b hab
  have energy (v : PrimeSpace) :
      gasEnergy v = Real.log (((ofPrimeFinsupp v : ℕ) : ℝ)) := by
    simpa only [primeFactorization_ofPrimeFinsupp] using
      gasEnergy_factorization (ofPrimeFinsupp v)
  rw [energy a, energy b] at hab
  have hpos (v : PrimeSpace) : (0 : ℝ) < (ofPrimeFinsupp v : ℕ) := by
    exact_mod_cast (ofPrimeFinsupp v).2
  have hn := Real.log_injOn_pos (Set.mem_Ioi.mpr (hpos a)) (Set.mem_Ioi.mpr (hpos b)) hab
  apply ofPrimeFinsupp_injective
  exact_mod_cast hn

/-- No nonzero finite rational combination of prime angular frequencies vanishes. -/
theorem modeEnergy_linearIndependent : LinearIndependent ℚ modeEnergy := by
  classical
  rw [← LinearIndependent.iff_fractionRing ℤ ℚ, linearIndependent_iff']
  intro s g hg i hi
  let v (f : Nat.Primes → ℕ) : PrimeSpace := ∑ p ∈ s, Finsupp.single p (f p)
  have eval (f : Nat.Primes → ℕ) :
      gasEnergy (v f) = ∑ p ∈ s, (f p : ℝ) * modeEnergy p := by
    change energyHom _ = _
    simp only [v, map_sum]
    simp only [energyHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, gasEnergy_single]
  let pos (p : Nat.Primes) := (g p).toNat
  let neg (p : Nat.Primes) := (-g p).toNat
  have split (p : Nat.Primes) : (g p : ℝ) = (pos p : ℝ) - (neg p : ℝ) := by
    have h : g p = (pos p : ℤ) - (neg p : ℤ) := by dsimp [pos, neg]; omega
    exact_mod_cast h
  have same : gasEnergy (v pos) = gasEnergy (v neg) := by
    rw [eval, eval, ← sub_eq_zero, ← Finset.sum_sub_distrib]
    simpa only [zsmul_eq_mul, split, sub_mul] using hg
  have coord := congrArg (fun x : PrimeSpace => x i) (gasEnergy_injective same)
  simp [v, Finset.sum_apply', Finsupp.single_apply, hi] at coord
  dsimp [pos, neg] at coord
  omega

/-- Two distinct prime modes never both complete integer turns at a nonzero time. -/
theorem no_common_period {p q : Nat.Primes} (hpq : p ≠ q) {t : ℝ} (ht : t ≠ 0) :
    ¬ ∃ m n : ℤ, t * modeEnergy p = 2 * Real.pi * m ∧
      t * modeEnergy q = 2 * Real.pi * n := by
  classical
  rintro ⟨m, n, hm, hn⟩
  have cross : (n : ℝ) * modeEnergy p - (m : ℝ) * modeEnergy q = 0 := by
    suffices t * ((n : ℝ) * modeEnergy p - (m : ℝ) * modeEnergy q) = 0 from
      (mul_eq_zero.mp this).resolve_left ht
    linear_combination (n : ℝ) * hm - (m : ℝ) * hn
  have hli := (LinearIndependent.iff_fractionRing ℤ ℚ).mpr modeEnergy_linearIndependent
  let coeff (r : Nat.Primes) := if r = p then n else -m
  have hsum : ∑ r ∈ ({p, q} : Finset Nat.Primes), coeff r • modeEnergy r = 0 := by
    simpa [coeff, hpq, hpq.symm, zsmul_eq_mul, sub_eq_add_neg] using cross
  have hzero := linearIndependent_iff'.mp hli {p, q} coeff hsum p (by simp)
  have nzero : n = 0 := by simpa [coeff] using hzero
  have : t * modeEnergy q = 0 := by simpa [nzero] using hn
  exact (mul_ne_zero ht (modeEnergy_pos q).ne') this

/-- The rational span of prime angular frequencies with prime index at most `N`. -/
noncomputable def cutoffFrequencySpace (N : ℕ) : Submodule ℚ ℝ :=
  Submodule.span ℚ (Set.range fun p : N.primesLE =>
    modeEnergy ⟨p.val, Nat.prime_of_mem_primesLE p.property⟩)

/-- Each active prime adds one independent rational frequency at the cutoff. -/
theorem cutoff_finrank (N : ℕ) :
    Module.finrank ℚ (cutoffFrequencySpace N) = Nat.primeCounting N := by
  let prime (p : N.primesLE) : Nat.Primes := ⟨p.val, Nat.prime_of_mem_primesLE p.property⟩
  have hinj : Function.Injective prime := by
    intro p q h
    exact Subtype.ext (congrArg (fun x : Nat.Primes => x.val) h)
  change Module.finrank ℚ (Submodule.span ℚ (Set.range (modeEnergy ∘ prime))) = _
  rw [finrank_span_eq_card (modeEnergy_linearIndependent.comp prime hinj), Fintype.card_coe,
    Nat.primesLE_card_eq_primeCounting]

/-- Increasing the prime cutoff eventually exceeds every finite rational dimension. -/
theorem cutoff_finrank_tendsto :
    Filter.Tendsto (fun N => Module.finrank ℚ (cutoffFrequencySpace N)) Filter.atTop Filter.atTop := by
  simpa only [cutoff_finrank] using Nat.tendsto_primeCounting

/-- Simultaneous approximation in turns. Among the first `Q^k` positive
samples one is within `1/Q` of an integer in every coordinate. -/
theorem simultaneous_return {k Q : ℕ} (hQ : 0 < Q) (freq : Fin k → ℝ) :
    ∃ j : ℕ, 0 < j ∧ j ≤ Q ^ k ∧ ∀ i, ∃ z : ℤ, |j * freq i - z| < 1 / Q := by
  have hpos : 0 < (Q : ℝ) := by exact_mod_cast hQ
  let phase (n : ℕ) (i : Fin k) := Int.fract (n * freq i)
  let index (n : ℕ) (i : Fin k) : Fin Q :=
    ⟨⌊phase n i * Q⌋₊, (Nat.floor_lt (mul_nonneg (Int.fract_nonneg _) hpos.le)).mpr
      (mul_lt_of_lt_one_left hpos (Int.fract_lt_one _))⟩
  obtain ⟨a, b, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun n : Fin (Q ^ k + 1) => index n) (by simp)
  wlog hab : a < b generalizing a b
  · exact this b a (Ne.symm hne) heq.symm (lt_of_le_of_ne (le_of_not_gt hab) hne.symm)
  refine ⟨b.val - a.val, Nat.sub_pos_of_lt hab, by omega, fun i => ?_⟩
  refine ⟨⌊b.val * freq i⌋ - ⌊a.val * freq i⌋, ?_⟩
  have hi := congrArg Fin.val (congrFun heq i)
  change ⌊phase a i * Q⌋₊ = ⌊phase b i * Q⌋₊ at hi
  have hcast : ∀ n : ℕ, (⌊phase n i * Q⌋₊ : ℤ) = ⌊phase n i * Q⌋ :=
    fun n => Int.natCast_floor_eq_floor (mul_nonneg (Int.fract_nonneg _) hpos.le)
  have hf : ⌊phase b i * Q⌋ = ⌊phase a i * Q⌋ := by rw [← hcast, ← hcast, hi]
  have hd := Int.abs_sub_lt_one_of_floor_eq_floor hf
  rw [← sub_mul, abs_mul, abs_of_pos hpos] at hd
  calc
    |((b.val - a.val : ℕ) : ℝ) * freq i - ↑(⌊b.val * freq i⌋ - ⌊a.val * freq i⌋)|
        = |phase b i - phase a i| := by
          rw [Nat.cast_sub (le_of_lt hab), Int.cast_sub]
          congr 1
          simp only [phase, Int.fract]
          ring
    _ < 1 / Q := (lt_div_iff₀ hpos).mpr hd

/-- At some sample from `1` to `Q^k`, all selected modes complete a whole
number of turns up to tolerance `1/Q`. The bound is on the search horizon. -/
theorem prime_phase_return {k Q : ℕ} (hQ : 0 < Q) (modes : Fin k → Nat.Primes) (step : ℝ) :
    ∃ j : ℕ, 0 < j ∧ j ≤ Q ^ k ∧ ∀ i, ∃ z : ℤ,
      |j * (step * modeEnergy (modes i) / (2 * Real.pi)) - z| < 1 / Q :=
  simultaneous_return hQ _

end Unification.PrimePhaseCycles

#print axioms Unification.PrimePhaseCycles.prime_phase_factor
#print axioms Unification.PrimePhaseCycles.pairwise_beat
#print axioms Unification.PrimePhaseCycles.gasEnergy_injective
#print axioms Unification.PrimePhaseCycles.modeEnergy_linearIndependent
#print axioms Unification.PrimePhaseCycles.no_common_period
#print axioms Unification.PrimePhaseCycles.cutoff_finrank
#print axioms Unification.PrimePhaseCycles.cutoff_finrank_tendsto
#print axioms Unification.PrimePhaseCycles.simultaneous_return
#print axioms Unification.PrimePhaseCycles.prime_phase_return
