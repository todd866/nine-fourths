import Unification.CriticalClockSectors

/-!
# Multiplicative labels from equilibrium cylinder probabilities

For a BC isometry at label `n`, the imaginary-time eigenvalue at inverse
temperature `β` is `exp (-β log n)`. We use the KMS identity on that specific
pair of observables. At critical temperature the reciprocal range probability
is the positive integer label. A distinct instrument measures divisibility of
the product of the base label and the independent spectator's scale.
-/

namespace Unification.ClockCylinderScale

open CyclicTimeRecord CriticalClockSectors

noncomputable def rangeWeight (β : ℝ) (n : ℕ+) : ℝ := Real.exp (-β * Real.log (n : ℝ))

/-- Algebraic step of the KMS calculation. The second hypothesis on `φ` is its
KMS identity for the analytic eigenisometry and its adjoint. -/
theorem range_of_kms {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    (φ : A →ₗ[ℂ] ℂ) (hφ : φ 1 = 1) (u : A) (hu : star u * u = 1) (β : ℝ) (n : ℕ+)
    (hkms : φ (u * star u) = φ (star u * ((rangeWeight β n : ℂ) • u))) :
    φ (u * star u) = (rangeWeight β n : ℂ) := by
  rw [hkms, mul_smul_comm, hu, map_smul, hφ, smul_eq_mul, mul_one]

theorem range_weight_mul (β : ℝ) (m n : ℕ+) :
    rangeWeight β (m*n) = rangeWeight β m * rangeWeight β n := by
  unfold rangeWeight
  have hm : (m : ℝ) ≠ 0 := by exact_mod_cast m.ne_zero
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast n.ne_zero
  push_cast
  rw [Real.log_mul hm hn, mul_add, Real.exp_add]

theorem log_cost (β : ℝ) (n : ℕ+) :
    -Real.log (rangeWeight β n) = β * Real.log (n : ℝ) := by simp [rangeWeight]

theorem critical_access (n : ℕ+) : (rangeWeight 1 n)⁻¹ = (n : ℝ) := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast n.pos
  simp [rangeWeight, Real.exp_neg, Real.exp_log hn]

/-- In a product state the inherited isometry ranges retain their original
probability when the detector ignores the spectator. -/
theorem inherited_range (β : ℝ) (n : ℕ+) :
    (∑ a : Ancilla, rangeWeight β n * spectator β a) = rangeWeight β n := by
  rw [← Finset.mul_sum, spectator_normalized, mul_one]

/-- Given spectator scale `r`, the total divisibility event is an ordinary base
cylinder at the reduced divisor `n / gcd n r`. -/
theorem reduced_divisor {n : ℕ} (hn : 0 < n) (r m : ℕ) :
    n ∣ r*m ↔ n / n.gcd r ∣ m := by
  let g := n.gcd r
  have hg : 0 < g := Nat.gcd_pos_of_pos_left r hn
  have hn' : g * (n / g) = n := Nat.mul_div_cancel' (Nat.gcd_dvd_left n r)
  have hr' : g * (r / g) = r := Nat.mul_div_cancel' (Nat.gcd_dvd_right n r)
  have h : n ∣ r*m ↔ n/g ∣ (r/g)*m := by
    calc
      _ ↔ g * (n/g) ∣ g * ((r/g)*m) := by rw [hn', ← Nat.mul_assoc, hr']
      _ ↔ _ := Nat.mul_dvd_mul_iff_left hg
  exact h.trans ⟨(Nat.coprime_div_gcd_div_gcd hg).dvd_of_dvd_mul_left,
    fun hd ↦ dvd_mul_of_dvd_right hd _⟩

/-- Critical total-divisibility measurement against the spectator's Gibbs state.
The instrument has positive integer inputs. -/
noncomputable def totalCylinder (n : ℕ) : ℝ :=
  ∑ a : Ancilla, spectator 1 a * (1 / ((n / n.gcd (scale a) : ℕ) : ℝ))

theorem total_formula (n : ℕ) :
    totalCylinder n =
      (16 + 10 * (n.gcd 16 : ℝ) + (n.gcd 256 : ℝ)) / (27 * (n : ℝ)) := by
  have hdiv (r : ℕ) : (1 : ℝ) / ((n / n.gcd r : ℕ) : ℝ) = (n.gcd r : ℝ) / n := by
    rw [Nat.cast_div_charZero (Nat.gcd_dvd_left n r)]
    simp [div_eq_mul_inv, mul_comm]
  simp only [totalCylinder, hdiv, Fintype.sum_sum_type, scale, spectator, shift, critical_ratio]
  norm_num [normalization, nsmul_eq_mul]
  ring

theorem dyadic_test : totalCylinder 2 = 19/27 ∧ totalCylinder 16 = 4/9 ∧
    totalCylinder 16 ≠ (totalCylinder 2)^4 := by
  norm_num [total_formula, Nat.gcd]

/-- Even changing the one-step probability cannot fit both the first and fourth
dyadic cylinder with a single geometric progression. -/
theorem no_dyadic_ratio : ¬ ∃ r : ℝ, r = totalCylinder 2 ∧ r^4 = totalCylinder 16 := by
  rintro ⟨r, rfl, he⟩
  exact dyadic_test.2.2 he.symm

/-- An odd factor composes exactly because every spectator scale is a power of two. -/
theorem odd_factor {m : ℕ} (hm : Odd m) (n : ℕ) :
    totalCylinder (m*n) = totalCylinder n / m := by
  have h₄ : m.Coprime 16 := hm.coprime_two_right.pow_right 4
  have h₈ : m.Coprime 256 := hm.coprime_two_right.pow_right 8
  rw [total_formula, total_formula, h₄.gcd_mul_left_cancel n, h₈.gcd_mul_left_cancel n,
    Nat.cast_mul]
  ring

theorem odd_cylinder {m : ℕ} (hm : Odd m) : totalCylinder m = 1 / (m : ℝ) := by
  have h := odd_factor hm 1
  norm_num [total_formula 1] at h
  simpa [one_div] using h

/-- Coprime labels still compose. The failure in the control is at repeated
applications of the dyadic generator. -/
theorem coprime_cylinders {m n : ℕ} (h : m.Coprime n) :
    totalCylinder (m*n) = totalCylinder m * totalCylinder n := by
  have ho : Odd m ∨ Odd n := by
    obtain hm | hm := Nat.even_or_odd m
    · obtain hn | hn := Nat.even_or_odd n
      · exact False.elim (Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 2)
          (even_iff_two_dvd.mp hm) (even_iff_two_dvd.mp hn) h)
      · exact Or.inr hn
    · exact Or.inl hm
  obtain hm | hn := ho
  · rw [odd_factor hm, odd_cylinder hm]
    ring
  · rw [Nat.mul_comm, odd_factor hn, odd_cylinder hn]
    ring

/-- Once the divisor includes all the spectator's dyadic factors, the total
probability is exactly `16/n`. -/
theorem saturated_tail {n : ℕ} (h : 256 ∣ n) : totalCylinder n = 16 / (n : ℝ) := by
  rw [total_formula, Nat.gcd_eq_right (dvd_trans (by decide : 16 ∣ 256) h), Nat.gcd_eq_right h]
  push_cast
  ring

/-- Total divisibility by `2^k` at any temperature. If the spectator contributes
more than `k` twos, the base is unrestricted and the tail argument is zero. -/
noncomputable def totalDyadic {β : ℝ} (T : KMSTail β) (k : ℕ) : ℝ :=
  ∑ a : Ancilla, spectator β a * T.tail (k - shift a)

theorem first_four {β : ℝ} (T : KMSTail β) {k : ℕ} (hk : k ≤ 4) :
    totalDyadic T k = (1 / normalization β) * ratio β ^ k + (1 - 1 / normalization β) := by
  have h₄ : k-4 = 0 := by omega
  have h₈ : k-8 = 0 := by omega
  have hsum := spectator_normalized β
  simp [Fintype.sum_sum_type, spectator, shift, nsmul_eq_mul] at hsum
  simp [totalDyadic, Fintype.sum_sum_type, spectator, shift, tail_eq, nsmul_eq_mul, h₄, h₈]
  linarith

/-- A single measured value can set an effective geometric ratio. At every finite
positive inverse temperature its square already underestimates the next cylinder. -/
theorem retuning_fails {β : ℝ} (hβ : 0 < β) (T : KMSTail β) :
    (totalDyadic T 1)^2 < totalDyadic T 2 := by
  let a := 1 / normalization β
  let q := ratio β
  have ha : 0 < a := one_div_pos.mpr (normalization_pos β)
  have hZ : 1 < normalization β := by
    have hq := (ratio_bounds hβ).1
    unfold normalization
    linarith [pow_pos hq 4, pow_pos hq 8]
  have ha' : 0 < 1-a := by
    apply sub_pos.mpr
    exact (div_lt_iff₀ (normalization_pos β)).2 (by simpa using hZ)
  have hq' : 0 < 1-q := sub_pos.mpr (ratio_bounds hβ).2
  rw [first_four T (by decide : 1 ≤ 4), first_four T (by decide : 2 ≤ 4), pow_one]
  change (a*q + (1-a))^2 < a*q^2 + (1-a)
  nlinarith [mul_pos (mul_pos ha ha') (sq_pos_of_pos hq')]

/-- A compositional alternative generator can agree with every dyadic calibration.
Here the alternative energy of a label is the logarithm of `stretched n`. -/
def stretched (n : ℕ) : ℕ := n * 2^(n.factorization 3)

theorem stretched_mul {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    stretched (m*n) = stretched m * stretched n := by
  simp only [stretched, Nat.factorization_mul hm hn, Finsupp.add_apply, pow_add]
  ring

theorem stretched_dyadic (k : ℕ) : stretched (2^k) = 2^k := by
  simp [stretched, Nat.prime_two.factorization_pow]

theorem stretched_three : stretched 3 = 6 := by
  norm_num [stretched, Nat.prime_three.factorization_self]

end Unification.ClockCylinderScale

#print axioms Unification.ClockCylinderScale.range_of_kms
#print axioms Unification.ClockCylinderScale.range_weight_mul
#print axioms Unification.ClockCylinderScale.critical_access
#print axioms Unification.ClockCylinderScale.reduced_divisor
#print axioms Unification.ClockCylinderScale.total_formula
#print axioms Unification.ClockCylinderScale.dyadic_test
#print axioms Unification.ClockCylinderScale.coprime_cylinders
#print axioms Unification.ClockCylinderScale.saturated_tail
#print axioms Unification.ClockCylinderScale.retuning_fails

#print axioms Unification.ClockCylinderScale.stretched_mul
#print axioms Unification.ClockCylinderScale.stretched_dyadic
#print axioms Unification.ClockCylinderScale.stretched_three
