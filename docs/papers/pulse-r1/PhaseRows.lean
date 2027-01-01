import Mathlib

/-! Phase samples and coarse products. All operation counts below refer to the
specified separate processing model. The rank floor is an explicit premise. -/
namespace PhaseRows

/-- Any linear analysis map admitting strict relative reconstruction on every
nonzero signal needs at least as many complex readings as independent digits.
The decoder need only send zero to zero. -/
theorem samples {d h : ℕ}
    (A : (Fin (d^3) → ℂ) →ₗ[ℂ] (Fin h → ℂ))
    (B : (Fin h → ℂ) → (Fin (d^3) → ℂ)) (zero : B 0 = 0)
    (err : ∀ x, x ≠ 0 → ‖B (A x) - x‖ < ‖x‖) : d^3 ≤ h := by
  have inj : Function.Injective A := by
    intro x y he
    by_contra ne
    have v := err (x-y) (sub_ne_zero.mpr ne)
    rw [map_sub, he, sub_self, zero, zero_sub, norm_neg] at v
    exact lt_irrefl _ v
  simpa using A.finrank_le_finrank_of_injective inj

/-- Componentwise enumeration of every coarse triangle in every row. -/
theorem expanded {d h b : ℕ} (rows : d^3 ≤ h) :
    (b*d)^3 ≤ h*b^3 := by
  rw [mul_pow, mul_comm (b^3)]
  exact Nat.mul_le_mul_right _ rows

/-- The supplied coarse address count alone has the claimed exponent. -/
theorem addresses (d : ℕ) : ((d^3)^3)^4 = ((d^3)*d)^9 := by ring

/-- Charge r products per coarse contraction, independently per reading. -/
theorem separate {d b h r : ℕ} (rows : d^3 ≤ h) (rank : b^9 ≤ r^4) :
    (b*d)^9 * d^3 ≤ (h*r)^4 := by
  calc
    _ = (d^3)^4 * b^9 := by ring
    _ ≤ h^4 * r^4 := Nat.mul_le_mul (Nat.pow_le_pow_left rows 4) rank
    _ = _ := (mul_pow h r 4).symm

theorem layout {d h r : ℕ} (rows : d^3 ≤ h) (rank : (d^3)^9 ≤ r^4) :
    (d^4)^39 ≤ (h*r)^16 := by
  have e := Nat.pow_le_pow_left (separate rows rank) 4
  convert e using 1 <;> ring

/-- Even if different rows have different costs, a per-row fourth-power
floor on every row is a floor on their sum via the least cost. -/
theorem varying {d b h : ℕ} (pos : 0 < h) (rows : d^3 ≤ h)
    (cost : Fin h → ℕ) (rank : ∀ i, b^9 ≤ (cost i)^4) :
    (b*d)^9 * d^3 ≤ (∑ i, cost i)^4 := by
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ cost
    ⟨⟨0,pos⟩, Finset.mem_univ _⟩
  have tot : h * cost i ≤ ∑ j, cost j := by
    simpa using (Finset.sum_le_sum hi : ∑ _j : Fin h, cost i ≤ ∑ j, cost j)
  exact le_trans (separate rows (rank i)) (Nat.pow_le_pow_left tot 4)

/-- Each group receives at most q samples. Groups are charged separately,
each at least the coarse rank. -/
theorem grouped {d b h g q w r : ℕ} (rows : d^3 ≤ h)
    (cover : h ≤ g*q) (bill : g*r ≤ w) (rank : b^9 ≤ r^4) :
    (b*d)^9 * d^3 ≤ (q*w)^4 := by
  apply le_trans (separate rows rank)
  apply Nat.pow_le_pow_left
  calc
    h*r ≤ (g*q)*r := Nat.mul_le_mul_right _ cover
    _ = q*(g*r) := by ring
    _ ≤ q*w := Nat.mul_le_mul_left _ bill

theorem sharing {d b h g q w r k : ℕ} (hd : 0 < d) (hb : 0 < b)
    (rows : d^3 ≤ h) (cover : h ≤ g*q) (bill : g*r ≤ w)
    (rank : b^9 ≤ r^4) (budget : w^4 ≤ k*(b*d)^9) : d^3 ≤ k*q^4 := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < (b*d)^9 by positivity)
  calc
    _ ≤ (q*w)^4 := grouped rows cover bill rank
    _ = q^4*w^4 := mul_pow q w 4
    _ ≤ q^4*(k*(b*d)^9) := Nat.mul_le_mul_left _ budget
    _ = _ := by ring

/-- The closest pair of digit frequencies has spacing g. The range
bound and the half-turn condition imply a minimum observation span. -/
theorem span {d g T : ℝ} (hd : 1 < d) (ht : 0 ≤ T)
    (packing : (d^3-1)*g ≤ 3*(d-1)) (arc : 1 ≤ 2*T*g) :
    d^2 + d + 1 ≤ 6*T := by
  have aux : (d^2+d+1)*g ≤ 3 := by
    apply le_of_mul_le_mul_left _ (sub_pos.mpr hd)
    linarith only [packing]
  nlinarith only [mul_le_mul_of_nonneg_left arc
    (show 0 ≤ d^2+d+1 by positivity), mul_le_mul_of_nonneg_left aux ht]

/-- The last useful sample is limited by cubic shear damping. -/
theorem visibility {d T t B : ℝ} (hd : 1 < d)
    (time : d^2 + d + 1 ≤ 6*T) (last : T ≤ t)
    (damping : t + t^3/3 ≤ B) : (d^4)^3 ≤ (648*B)^2 := by
  have h : d^2 ≤ 6*t := by linarith
  have ht : 0 ≤ t := by nlinarith
  have m := pow_le_pow_left₀ (sq_nonneg d) h 3
  have s : d^6 ≤ 648*B := by linarith
  rw [show (d^4)^3 = (d^6)^2 by ring]
  exact pow_le_pow_left₀ (by positivity) s 2

/-- The radix schedule ends before d² and suffices under the same
order of damping budget, conditional on the character construction. -/
theorem schedule {d t : ℝ} (hd : 1 ≤ d) (ht : 0 ≤ t) (last : t ≤ d^2) :
    t + t^3/3 ≤ 4*d^6/3 := by
  have a := pow_le_pow_left₀ ht last 3
  have b := pow_le_pow_right₀ hd (show 2 ≤ 6 by decide)
  linarith

end PhaseRows
