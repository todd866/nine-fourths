import Mathlib

/-! Scalar bounds for one shear carrier. The packing, timing and viscous
inequalities are hypotheses. The PDE and the phase table are in Section 24. -/
namespace CarrierRate

/-- Three separate obstructions to a digit width d. T is the last reading
time, J the sampling cap, k the carrier and B the damping budget. -/
theorem necessary {d k T J B : ℝ} (hd : 0 ≤ d) (hk : 1 ≤ k)
    (ht : 0 ≤ T) (hj : 0 ≤ J) (pack : d^2 ≤ 6*k*T)
    (span : d^3 ≤ 2*J*T) (vis : k^2*(T+T^3/3) ≤ B) :
    d^4 ≤ 36*B ∧ d^7 ≤ 216*B*J ∧ d^9 ≤ 24*B*J^3 := by
  have p : d^4 ≤ 36*k^2*T^2 := by
    convert pow_le_pow_left₀ (sq_nonneg d) pack 2 using 1 <;> ring
  have damp : k^2*T^3 ≤ 3*B := by
    nlinarith [mul_nonneg (sq_nonneg k) ht]
  have hT : T^2 ≤ T+T^3/3 := by
    nlinarith [mul_nonneg ht (sq_nonneg (2*T-3))]
  refine ⟨?_, ?_, ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left hT (sq_nonneg k)]
  · calc
      d^7 = d^4*d^3 := by ring
      _ ≤ (36*k^2*T^2)*(2*J*T) :=
        mul_le_mul p span (by positivity) (by positivity)
      _ = 72*J*(k^2*T^3) := by ring
      _ ≤ 72*J*(3*B) := by gcongr
      _ = _ := by ring
  · have t : T^3 ≤ 3*B := by
      have h : 1 ≤ k^2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right h (show 0 ≤ T^3 by positivity)]
    calc
      d^9 = (d^3)^3 := by ring
      _ ≤ (2*J*T)^3 := by gcongr
      _ = 8*J^3*T^3 := by ring
      _ ≤ 8*J^3*(3*B) := by gcongr
      _ = _ := by ring

/-- The schedule chooses T = max(1,d³/J). The integer ceiling carrier
obeys one of the two size bounds in small. -/
theorem sufficient {d k T J M : ℝ} (hd : 1 ≤ d) (hk : 0 ≤ k)
    (hj : 0 < J) (ht : T = max 1 (d^3/J))
    (small : k ≤ 2 ∨ k*T ≤ 2*d^2)
    (a : d^4 ≤ M) (b : d^7 ≤ M*J) (c : d^9 ≤ M*J^3) :
    d^3 ≤ J*T ∧ k^2*(T+T^3/3) ≤ 16*M/3 := by
  have t : 1 ≤ T := ht.symm ▸ le_max_left _ _
  have pos : 0 < T := by linarith
  have s : d^3/J ≤ T := ht.symm ▸ le_max_right _ _
  refine ⟨by rw [mul_comm]; exact (div_le_iff₀ hj).mp s, ?_⟩
  have bounds : T^3 ≤ M ∧ d^4*T ≤ M := by
    rcases le_total (d^3/J) 1 with h | h
    · rw [ht, max_eq_left h, one_pow, mul_one]
      exact ⟨le_trans (one_le_pow₀ hd) a, a⟩
    · rw [ht, max_eq_right h, div_pow, ← mul_div_assoc]
      constructor
      · apply (div_le_iff₀ (by positivity : 0 < J^3)).mpr
        convert c using 1
        ring
      · apply (div_le_iff₀ hj).mpr
        convert b using 1
        ring
  have budget : k^2*T^3 ≤ 4*M := by
    rcases small with h | h
    · nlinarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hk h 2)
          (show 0 ≤ T^3 by positivity), bounds.1]
    · nlinarith [mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by positivity : 0 ≤ k*T) h 2) pos.le, bounds.2]
  have cube : T ≤ T^3 := by nlinarith [mul_nonneg pos.le (sq_nonneg (T-1))]
  nlinarith [mul_le_mul_of_nonneg_left cube (sq_nonneg k)]

/-- Ceiling the desired frequency keeps both the aperture and the cost
under control. -/
theorem carrier {d T : ℝ} (hd : 0 < d) (ht : 0 < T) :
    let k : ℝ := ↑⌈d^2/T⌉₊
    1 ≤ k ∧ d^2 ≤ k*T ∧ (k ≤ 2 ∨ k*T ≤ 2*d^2) := by
  dsimp
  have h := Nat.le_ceil (d^2/T)
  have hpos : 0 < ⌈d^2/T⌉₊ := Nat.ceil_pos.mpr (by positivity)
  have hlt := Nat.ceil_lt_add_one (show 0 ≤ d^2/T by positivity)
  refine ⟨by exact_mod_cast hpos, (div_le_iff₀ ht).mp h, ?_⟩
  rcases le_total (d^2/T) 1 with e | e
  · left; linarith
  · right
    apply (le_div_iff₀ ht).mp
    rw [mul_div_assoc]
    linarith

/-- A side at least B/L forces a rate proportional to its row count. -/
theorem rate_floor {d B J L : ℝ} (hd : 0 < d) (hj : 0 ≤ J)
    (mixed : d^7 ≤ 216*B*J) (target : B ≤ L*d^4) : d^3 ≤ 216*L*J := by
  apply le_of_mul_le_mul_left _ (show 0 < d^4 by positivity)
  calc
    d^4*d^3 = d^7 := by ring
    _ ≤ 216*B*J := mixed
    _ ≤ 216*(L*d^4)*J := by gcongr
    _ = _ := by ring

/-- An exact column collision in the unit-duration schedule. -/
theorem probe_collision {d : ℝ} (hd : 1 < d) :
    (d-1)*(1/d^2 + 1/(d^2*(d-1))) = 1/d := by
  have h : 0 < d := by linarith
  have e : 0 < d-1 := by linarith
  field_simp
  ring

/-- From the assumed span floor, deduce the weaker bound d³ ≤ 2JT. -/
theorem spacing {d J T : ℝ} (hd : 2 ≤ d) (hj : 0 < J)
    (gap : (d^3-1)/J ≤ T) : d^3 ≤ 2*J*T := by
  have h := (div_le_iff₀ hj).mp gap
  have h' := pow_le_pow_left₀ (show (0:ℝ) ≤ 2 by norm_num) hd 3
  nlinarith

/-- The chosen duration and integer carrier fit the rate, probe aperture
and damping budget. Construction of the orthogonal columns is written. -/
theorem schedule {d J B : ℝ} (hd : 1 ≤ d) (hj : 0 < J)
    (budget : 16*max (d^4) (max (d^7/J) (d^9/J^3))/3 ≤ B) :
    let U := max 1 (d^3/J)
    let k : ℝ := ↑⌈d^2/U⌉₊
    1 ≤ k ∧ d^2 ≤ k*U ∧ d^3 ≤ J*U ∧ k^2*(U+U^3/3) ≤ B := by
  let U := max 1 (d^3/J)
  have hu : 0 < U := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  obtain ⟨hk, fit, small⟩ := carrier (show 0 < d by linarith) hu
  let M := max (d^4) (max (d^7/J) (d^9/J^3))
  have a : d^4 ≤ M := le_max_left _ _
  have b : d^7/J ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have c : d^9/J^3 ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have h := sufficient hd (le_trans zero_le_one hk) hj (show U = _ from rfl)
    small a ((div_le_iff₀ hj).mp b) ((div_le_iff₀ (by positivity : 0 < J^3)).mp c)
  exact ⟨hk, fit, h.1, h.2.trans budget⟩

/-- Allow an arbitrary coarse side b. A padded target N and the damping
bound force a lower bound on the number of coarse triples. -/
theorem addresses {N b d B L : ℝ} (hn : 0 < N)
    (fit : N ≤ b*d) (vis : d^4 ≤ 36*B) (linear : B ≤ L*N) :
    N^9 ≤ (36*L)^3 * (b^3)^4 := by
  have h : N^3 ≤ 36*L*b^4 := by
    apply le_of_mul_le_mul_left _ hn
    calc
      N*N^3 = N^4 := by ring
      _ ≤ (b*d)^4 := by gcongr
      _ = b^4*d^4 := by ring
      _ ≤ b^4*(36*B) := by gcongr
      _ ≤ b^4*(36*(L*N)) := by gcongr
      _ = _ := by ring
  convert pow_le_pow_left₀ (by positivity : 0 ≤ N^3) h 3 using 1 <;> ring

/-- At a fixed sampling rate the corresponding floor is steeper. -/
theorem slow_addresses {N b d B L J : ℝ} (hn : 0 < N) (hb : 0 ≤ b)
    (hj : 0 ≤ J) (fit : N ≤ b*d) (span : d^9 ≤ 24*B*J^3) (linear : B ≤ L*N) :
    N^8 ≤ 24*L*J^3 * (b^3)^3 := by
  apply le_of_mul_le_mul_left _ hn
  calc
    N*N^8 = N^9 := by ring
    _ ≤ (b*d)^9 := by gcongr
    _ = b^9*d^9 := by ring
    _ ≤ b^9*(24*B*J^3) := by gcongr
    _ ≤ b^9*(24*(L*N)*J^3) := by gcongr
    _ = _ := by ring

end CarrierRate
