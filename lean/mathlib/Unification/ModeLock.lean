import Unification.TimeInfiniteD

namespace ModeLock
open Unification.TimeInfiniteD
noncomputable section

/-- Project the frequencies perpendicular to the locked combination.
A second integer combination can stop only if the scaled labels agree. -/
theorem residual_ne_zero (s r : Nat.Primes →₀ ℤ) (k n : ℤ)
    (nonparallel : n • s ≠ k • r) :
    frequency (n • s) - frequency (k • r) ≠ 0 :=
  sub_ne_zero.mpr (fun he => nonparallel
    (Unification.CombinationTones.integerCombinationTone_injective he))

/-- At a pure lock the stored value u equals cos φ and v equals sin φ. -/
theorem lock_bound (K u v δ : ℝ) (hK : 0 < K) (unit : u^2 + v^2 = 1)
    (lock : δ = K*u*v) : |δ| ≤ K/2 := by
  have h : |u*v| ≤ 1/2 := abs_le.mpr
    ⟨by nlinarith [sq_nonneg (u+v)], by nlinarith [sq_nonneg (u-v)]⟩
  rw [lock, mul_assoc, abs_mul, abs_of_pos hK]
  linarith [mul_le_mul_of_nonneg_left h hK.le]

theorem positive_determinant (K u v : ℝ) (hK : 0 < K) (unit : u^2+v^2=1) :
    0 < (-K*u^2)*(-1) - (-K*v)*(-v) ↔ 1/2 < u^2 := by
  rw [show (-K*u^2)*(-1) - (-K*v)*(-v) = K*(u^2-v^2) by ring,
    mul_pos_iff_of_pos_left hK]
  constructor <;> intro h <;> linarith

/-- A sinusoid at a nonzero beat frequency drives m' = cos(φ) - m.
The periodic response has cosine and sine coefficients a and b. -/
theorem filtered_power (ω a b : ℝ) (cosine : b*ω = 1-a) (sine : -a*ω = -b) :
    (a^2+b^2)/2 = 1/(2*(1+ω^2)) := by
  have hb : b = a*ω := by linarith
  have ha : a*(1+ω^2) = 1 := by rw [hb] at cosine; linarith
  rw [hb, eq_div_iff (by positivity : 2*(1+ω^2) ≠ 0)]
  linear_combination (a*(1+ω^2)+1)*ha

theorem negative_invasion (u ω a b : ℝ) (branch : 1/2 < u^2)
    (cosine : b*ω = 1-a) (sine : -a*ω = -b) :
    (a^2+b^2)/2 - u^2 < 0 := by
  rw [filtered_power ω a b cosine sine, sub_neg]
  apply lt_of_le_of_lt _ branch
  rw [div_le_iff₀ (by positivity : 0 < 2*(1+ω^2))]
  nlinarith [sq_nonneg ω]


/-- A nonzero integer probe missing a participating coordinate cannot
be proportional to the resident, whatever its harmonic order. -/
theorem missing_site (s r : Nat.Primes →₀ ℤ) (k n : ℤ)
    (hn : n ≠ 0) (hs : s ≠ 0) (p : Nat.Primes) (sp : s p = 0) (rp : r p ≠ 0) :
    n • s ≠ k • r := by
  intro he
  have h := congrArg (fun v : Nat.Primes →₀ ℤ => v p) he
  simp only [Finsupp.smul_apply, smul_eq_mul, sp, mul_zero] at h
  have hk := (mul_eq_zero.mp h.symm).resolve_right rp
  subst k
  rw [zero_smul] at he
  apply hs
  ext i
  have hi := congrArg (fun v : Nat.Primes →₀ ℤ => v i) he
  simp only [Finsupp.smul_apply, smul_eq_mul, Finsupp.zero_apply] at hi
  exact (mul_eq_zero.mp hi).resolve_left hn

/-- For the projected beat frequency, every proper-subset harmonic has
zero infinite-time complex mean. n is the integer squared length of r
and k is the integer dot product of s with r in the projection model. -/
theorem invisible (s r : Nat.Primes →₀ ℤ) (k n : ℤ)
    (hn : n ≠ 0) (hs : s ≠ 0) (p : Nat.Primes) (sp : s p = 0) (rp : r p ≠ 0) :
    let ν := (frequency (n • s) - frequency (k • r)) / (n : ℝ)
    Filter.Tendsto (fun T => Unification.TimeLineHull.timeAvg
      (fun t => Complex.exp (Complex.I * (ν * t))) T) Filter.atTop (nhds 0) := by
  intro ν
  have hν : ν ≠ 0 := div_ne_zero
    (residual_ne_zero s r k n (missing_site s r k n hn hs p sp rp)) (by exact_mod_cast hn)
  have h := Unification.TimeLineHull.tendsto_timeAvg_exp ν
  rw [ite_eq_right hν] at h
  exact h

end
end ModeLock
