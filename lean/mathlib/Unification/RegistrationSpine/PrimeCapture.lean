import Unification.RegistrationSpine.AlignmentPotential
import Unification.PrimePhaseCycles

/-!
# Near-maximal collective energy on a prime-log family

s indexes configurations, with no prescribed conversion into elapsed time.
Only relative phases enter. Three distinct log primes rule out exact
reunion away from the origin. Pigeonholing N-1 phase differences
gives a quantitative substitute for every finite family.
-/
namespace Unification.RegistrationSpine.PrimeCapture
open AlignmentPotential CommonReceiver AlignmentArrow Primes PrimePhaseCycles Real
noncomputable section
variable {N k : ℕ}

def phases (p : Fin N → Nat.Primes) (s : ℝ) (i : Fin N) := s * modeEnergy (p i)

theorem turns {a b : ℝ} (h : Complex.exp (Complex.I * (a:ℂ)) =
    Complex.exp (Complex.I * (b:ℂ))) : ∃ m : ℤ, a - b = 2*π*m := by
  obtain ⟨m,hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  have e := congrArg Complex.im hm
  simp at e
  exact ⟨m,by linarith⟩

theorem distinct_gaps {p q r : Nat.Primes} (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r)
    {s : ℝ} (hs : s ≠ 0) (m n : ℤ)
    (a : s * modeEnergy q - s * modeEnergy p = 2*π*m)
    (b : s * modeEnergy r - s * modeEnergy p = 2*π*n) : False := by
  classical
  have cross : ((m:ℝ)-n)*modeEnergy p + n*modeEnergy q + -(m:ℝ)*modeEnergy r = 0 := by
    apply (mul_eq_zero.mp (show s * (((m:ℝ)-n)*modeEnergy p +
      n*modeEnergy q + -(m:ℝ)*modeEnergy r) = 0 from by
        linear_combination (n:ℝ) * a - (m:ℝ) * b)).resolve_left hs
  have li := (LinearIndependent.iff_fractionRing ℤ ℚ).mpr modeEnergy_linearIndependent
  let coeff (i : Nat.Primes) := if i = p then m-n else if i = q then n else -m
  have hsum : ∑ i ∈ ({p,q,r} : Finset Nat.Primes), coeff i • modeEnergy i = 0 := by
    simpa [coeff,pq,pr,qr,pq.symm,pr.symm,qr.symm,zsmul_eq_mul,add_assoc] using cross
  have z := linearIndependent_iff'.mp li {p,q,r} coeff hsum q (by simp)
  have nz : n = 0 := by simpa [coeff,pq.symm] using z
  rw [nz,Int.cast_zero,mul_zero,← mul_sub] at b
  exact pr (modeEnergy_linearIndependent.injective (sub_eq_zero.mp
    ((mul_eq_zero.mp b).resolve_left hs)).symm)

theorem no_exact (h : 1 ≤ N) (p : Fin N → Nat.Primes) {s : ℝ} (hs : s ≠ 0)
    {i j l : Fin N} (ij : p i ≠ p j) (il : p i ≠ p l) (jl : p j ≠ p l) :
    received (phases p s) < N := by
  refine lt_of_le_of_ne (maximum h _).1 fun e => ?_
  have aligned := (maximum h _).2.mp e
  obtain ⟨m,a⟩ := turns (aligned j i)
  obtain ⟨n,b⟩ := turns (aligned l i)
  exact distinct_gaps ij il jl hs m n a b

theorem chord (a b : ℝ) (m : ℤ) :
    Complex.normSq (Complex.exp (Complex.I * (a:ℂ)) - Complex.exp (Complex.I * (b:ℂ))) ≤
      (a-b-m*(2*π))^2 := by
  have e (t : ℝ) : Complex.exp (Complex.I * (t:ℂ)) = ⟨cos t,sin t⟩ := by
    rw [mul_comm,Complex.exp_mul_I,← Complex.ofReal_sin,← Complex.ofReal_cos]
    apply Complex.ext <;> simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
      Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im] <;> ring
  have d : Complex.normSq (Complex.exp (Complex.I * (a:ℂ)) -
      Complex.exp (Complex.I * (b:ℂ))) = 2 - 2 * cos (a-b) := by
    rw [e,e,Complex.normSq_apply,cos_sub]
    simp only [Complex.sub_re,Complex.sub_im]
    linear_combination sin_sq_add_cos_sq a + sin_sq_add_cos_sq b
  let t := (a-b-m*(2*π))/2
  have c := sin_sq_eq_half_sub t
  have z := cos_add_int_mul_two_pi (2*t) m
  rw [show 2*t + m*(2*π) = a-b by unfold t; ring] at z
  rw [← z] at c
  have sm : sin t ^ 2 ≤ t ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (sin t))
      (abs_sin_le_abs (x := t)) 2
  rw [d]
  unfold t at sm c
  linarith

/-- One reference removes the common phase. Only k differences must
return for k+1 modes. The upper bound is a search bound, not a rate. -/
theorem near {Q : ℕ} (hQ : 0 < Q) (p : Fin (k+1) → Nat.Primes) (step : ℝ) :
    ∃ j : ℕ, 0 < j ∧ j ≤ Q^k ∧
      (↑(k+1:ℕ) : ℝ) * (1 - (2*π/Q)^2) < received (phases p (j*step)) := by
  let f (i : Fin k) := step * (modeEnergy (p i.succ) - modeEnergy (p 0)) / (2*π)
  obtain ⟨j,hj,lim,hits⟩ := simultaneous_return hQ f
  let θ := phases p (j*step)
  have qpos : (0:ℝ) < Q := Nat.cast_pos.mpr hQ
  have b (i : Fin (k+1)) :
      Complex.normSq (wave θ i - wave θ 0) < (2*π/Q)^2 := by
    cases i using Fin.cases with
    | zero => rw [sub_self,map_zero]; positivity
    | succ i =>
      obtain ⟨m,hm⟩ := hits i
      refine (chord _ _ m).trans_lt ?_
      have e : θ i.succ - θ 0 - m*(2*π) = (j * f i - m) * (2*π) := by
        simp only [θ,phases,f]
        field_simp
      have a : |θ i.succ - θ 0 - m*(2*π)| < 2*π/Q := by
        rw [e,abs_mul,abs_of_pos (by positivity : 0 < 2*π)]
        convert mul_lt_mul_of_pos_right hm (by positivity : (0:ℝ) < 2*π) using 1
        ring
      simpa only [sq_abs] using pow_lt_pow_left₀ a (abs_nonneg _) (by decide : 2 ≠ 0)
  have small : cost (wave θ) (wave θ 0) < (↑(k+1:ℕ) : ℝ) * (2*π/Q)^2 := by
    have e := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => b i)
    simpa only [cost,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using e
  have h : 1 ≤ k+1 := Nat.succ_pos _
  have low : potential θ ≤ cost (wave θ) (wave θ 0) := (least h _ _).1
  refine ⟨j,hj,lim,?_⟩
  change _ < received θ
  linarith [split h θ]

/-- Any submaximal fractional threshold is crossed at arbitrarily large
labels. This gives no density or residence-time estimate. -/
theorem threshold (p : Fin (k+1) → Nat.Primes) {a : ℝ} (ha : a < 1) (L : ℝ) :
    ∃ s : ℝ, L < s ∧ (↑(k+1:ℕ) : ℝ) * a < received (phases p s) := by
  have d := sub_pos.mpr ha
  obtain ⟨Q,hQ⟩ := exists_nat_gt (2*π / Real.sqrt (1-a))
  have q : (0:ℝ) < Q := lt_trans (by positivity) hQ
  have u := (div_lt_iff₀ q).mpr (by
    rw [mul_comm (Real.sqrt _)]; exact (div_lt_iff₀ (Real.sqrt_pos.mpr d)).mp hQ :
    2*π < Real.sqrt (1-a)*Q)
  have b := pow_lt_pow_left₀ u (by positivity) (by decide : 2 ≠ 0)
  rw [Real.sq_sqrt d.le] at b
  obtain ⟨j,hj,_,e⟩ := near (Nat.cast_pos.mp q) p (|L|+1)
  refine ⟨j*(|L|+1),?_,lt_trans (mul_lt_mul_of_pos_left (by linarith : a < 1-(2*π/Q)^2)
    (by positivity : (0:ℝ) < ↑(k+1:ℕ))) e⟩
  have one : (1:ℝ) ≤ j := by exact_mod_cast hj
  exact lt_of_lt_of_le (by linarith [le_abs_self L] : L < |L|+1)
    (le_mul_of_one_le_left (by positivity) one)

end
end Unification.RegistrationSpine.PrimeCapture
#print axioms Unification.RegistrationSpine.PrimeCapture.turns
#print axioms Unification.RegistrationSpine.PrimeCapture.distinct_gaps
#print axioms Unification.RegistrationSpine.PrimeCapture.no_exact
#print axioms Unification.RegistrationSpine.PrimeCapture.chord
#print axioms Unification.RegistrationSpine.PrimeCapture.near
#print axioms Unification.RegistrationSpine.PrimeCapture.threshold
