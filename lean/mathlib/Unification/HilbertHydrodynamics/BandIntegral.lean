import Unification.HilbertHydrodynamics.FiniteHistory

/-!
# One reference turn across a multiplicative band

Logarithmic measure on [1,r] has vanishing nonzero integer moments
under the actual sample phase of prime r.
-/

noncomputable section
namespace HilbertSpine.Band
open Set Filter Topology Observation Bath Unification.Primes

def wave (r : Nat.Primes) (x : ℝ) : ℂ := rotor (period r) (Real.log x)

theorem wave_norm (r : Nat.Primes) (x : ℝ) : ‖wave r x‖ = 1 := rotor_norm _ _

theorem wave_ne (r : Nat.Primes) (x : ℝ) : wave r x ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [wave_norm]; exact one_ne_zero)

theorem wave_mul (r : Nat.Primes) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    wave r (x*y) = wave r x * wave r y := by
  unfold wave rotor
  rw [Real.log_mul hx.ne' hy.ne', ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem wave_scale (r : Nat.Primes) (m : ℕ) :
    wave r ((r.val : ℝ) ^ m) = 1 := by
  induction m with
  | zero => simp [wave, rotor]
  | succ m ih =>
    have hp : (0:ℝ) < r.val := by exact_mod_cast r.property.pos
    rw [pow_succ, wave_mul r (pow_pos hp m) hp, ih, one_mul]
    exact reference r

def integrand (r : Nat.Primes) (k : ℤ) (x : ℝ) : ℂ := wave r x ^ k / (x : ℂ)

theorem integrand_continuous (r : Nat.Primes) (k : ℤ) :
    ContinuousOn (integrand r k) (Icc 1 (r.val : ℝ)) := by
  intro x hx
  have h : 0 < x := lt_of_lt_of_le zero_lt_one hx.1
  have hw : ContinuousAt (wave r) x := by
    unfold wave rotor
    fun_prop (disch := exact h.ne')
  exact ((hw.zpow₀ k (Or.inl (wave_ne r x))).div Complex.continuous_ofReal.continuousAt
    (Complex.ofReal_ne_zero.mpr h.ne')).continuousWithinAt

theorem mellin (r : Nat.Primes) (k : ℤ) :
    (∫ x in (1:ℝ)..(r.val:ℝ), integrand r k x) =
      if k = 0 then (modeEnergy r : ℂ) else 0 := by
  have hr : (1:ℝ) < r.val := by exact_mod_cast r.property.one_lt
  have hp := zero_lt_one.trans hr
  by_cases hk : k = 0
  · subst k
    simp only [integrand, zpow_zero, one_div, ← Complex.ofReal_inv,
      intervalIntegral.integral_ofReal, integral_inv_of_pos zero_lt_one hp, div_one,
      modeEnergy, ite_true]
  rw [ite_eq_right hk]
  let a := (k : ℂ) * (-(period r : ℂ) * Complex.I)
  have ha : a ≠ 0 := by
    have kp : (k : ℂ) ≠ 0 := by exact_mod_cast hk
    exact mul_ne_zero kp (mul_ne_zero
      (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (period_pos r).ne')) Complex.I_ne_zero)
  have pw (x : ℝ) (hx : 0 < x) : (x : ℂ) ^ a = wave r x ^ k := by
    unfold wave rotor
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
      ← Complex.ofReal_log hx.le, ← Complex.exp_int_mul]
    congr 1
    unfold a
    push_cast
    ring
  have edge : ((r.val : ℝ) : ℂ) ^ a = 1 := by
    rw [pw _ hp, show wave r (r.val : ℝ) = 1 from reference r, one_zpow]
  have hne : a - 1 ≠ -1 := fun e => ha (by linear_combination e)
  calc
    _ = ∫ x in (1:ℝ)..(r.val:ℝ), (x : ℂ) ^ (a - 1) := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le hr.le] at hx
      have px := zero_lt_one.trans_le hx.1
      change integrand r k x = (x : ℂ) ^ (a - 1)
      rw [integrand, Complex.cpow_sub _ _ (Complex.ofReal_ne_zero.mpr px.ne'),
        Complex.cpow_one, pw x px]
    _ = 0 := by
      rw [integral_cpow (Or.inr ⟨hne, notMem_uIcc_of_lt zero_lt_one hp⟩), sub_add_cancel,
        edge, Complex.ofReal_one, Complex.one_cpow, sub_self, zero_div]

end HilbertSpine.Band

#print axioms HilbertSpine.Band.wave_norm
#print axioms HilbertSpine.Band.wave_ne
#print axioms HilbertSpine.Band.wave_mul
#print axioms HilbertSpine.Band.wave_scale
#print axioms HilbertSpine.Band.integrand_continuous
#print axioms HilbertSpine.Band.mellin
