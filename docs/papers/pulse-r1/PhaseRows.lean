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

/-- A rectangular trace of sides b*m, b*r, b yields a square trace on
cyclic cubing. The restriction and square rank floor enter as hypotheses. -/
theorem rectangle {b m r w : ℕ}
    (cube : (b*m*(b*r)*b)^9 ≤ (w^3)^4) :
    b^9 * (m*r)^3 ≤ w^4 := by
  by_contra! h
  have h' := Nat.pow_lt_pow_left h (by decide : 3 ≠ 0)
  apply (not_lt_of_ge cube)
  convert h' using 1 <;> ring

/-- A maximal prefix of whole fibres fits, leaving fewer than d slots. -/
theorem fibre_prefix {d a f : ℕ} (cap : f ≤ d) (exceeds : d^2 < a+f) :
    d^2-d+1 ≤ a := by
  have h : d ≤ d^2 := by simpa [sq] using Nat.le_mul_self d
  omega

/-- At least one group is no more expensive per reading than the whole
partition. No uniformity of group size or cost is assumed. -/
theorem density {g d : ℕ} (hd : 0 < d) (size cost : Fin g → ℕ)
    (cover : ∑ i, size i = d^3) :
    ∃ i, cost i * d^3 ≤ (∑ j, cost j) * size i := by
  have pos : 0 < ∑ i, size i := by rw [cover]; positivity
  have nonempty : (Finset.univ : Finset (Fin g)).Nonempty := by
    by_contra! e
    rw [e, Finset.sum_empty] at pos
    exact Nat.lt_irrefl _ pos
  by_contra! h
  have l := Finset.sum_lt_sum_of_nonempty nonempty (fun i _ => h i)
  rw [← Finset.mul_sum, ← Finset.sum_mul, cover] at l
  exact lt_irrefl _ l

/-- For a group of at most d² readings, the stronger rank floor rules out
low density if the total fourth-power budget multiplier is smaller than d. -/
theorem small_block {d t L : ℕ} (ht : 0 < t) (hd : L < d)
    (small : t ≤ d^2) (low : d^3 * t^3 ≤ L * t^4) : False := by
  have l : d^3 ≤ L*t := Nat.le_of_mul_le_mul_right
    (by convert low using 1; ring) (by positivity : 0 < t^3)
  have dp : 0 < d := Nat.zero_lt_of_lt hd
  have k := Nat.mul_lt_mul_of_pos_right hd (by positivity : 0 < d^2)
  exact (not_lt_of_ge l) ((Nat.mul_le_mul_left L small).trans_lt (by
    convert k using 1; ring))

/-- Each group's fourth-power floor is an input from the written
restriction argument. L multiplies the fourth power of the target cost. -/
theorem square_table {d g L q : ℕ} (hd : L < d) (t w : Fin g → ℕ)
    (pos : ∀ i, 0 < t i) (cover : ∑ i, t i = d^3) (cap : ∀ i, t i ≤ q)
    (floor : ∀ i, d^27 * (if t i ≤ d^2 then t i else d^2-d+1)^3 ≤ w i ^ 4)
    (budget : (∑ i, w i)^4 ≤ L * d^36) :
    d^3 * (d^2-d+1)^3 ≤ L * q^4 := by
  have dp : 0 < d := Nat.zero_lt_of_lt hd
  obtain ⟨i, hi⟩ := density dp t w cover
  let a := if t i ≤ d^2 then t i else d^2-d+1
  have low : d^3 * a^3 ≤ L * t i ^ 4 := by
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < d^36)
    calc
      _ = (d^27*a^3) * (d^3)^4 := by ring
      _ ≤ w i ^ 4 * (d^3)^4 := Nat.mul_le_mul_right _ (floor i)
      _ = (w i * d^3)^4 := (mul_pow _ _ _).symm
      _ ≤ ((∑ j, w j) * t i)^4 := Nat.pow_le_pow_left hi _
      _ = (∑ j, w j)^4 * t i ^ 4 := mul_pow _ _ _
      _ ≤ L * d^36 * t i ^ 4 := Nat.mul_le_mul_right _ budget
      _ = _ := by ring
  by_cases hs : t i ≤ d^2
  · exact (small_block (pos i) hd hs (by simpa [a,hs] using low)).elim
  · simp [a, hs] at low
    exact low.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (cap i) _))

theorem example_width {q : ℕ} (h : 16^3 * (16^2-16+1)^3 ≤ 1 * q^4) :
    490 ≤ q := by
  by_contra! e
  have k := Nat.pow_le_pow_left (show q ≤ 489 by omega) 4
  omega

end PhaseRows
