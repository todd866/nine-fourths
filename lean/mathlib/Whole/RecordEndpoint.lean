import Whole.RecordMatch

/-!
# What would a uniform matrix side require?

For exact real linear restrictions of the resolved vertex, a uniform
cutoff of order n^(3/4) is equivalent to the endpoint upper bound
O(n^(9/4)) for ordinary real matrix multiplication rank. The same
criterion holds for independent scalar channels. This distinguishes
a bound with a fixed constant from the known logarithmic exponent.

The cutoff is a choice of resolution. Neither identification with a
Reynolds number nor the physical use of a particular encoder is assumed.
-/

namespace Whole

/-- A bound on ordinary real rank, with one constant for all positive sides.
Fourth powers avoid real roots and preserve the endpoint exponent. -/
def MatrixRankEndpoint : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, 0 < n → recordMatrixRank n ^ 4 ≤ C * n ^ 9

/-- Every side n can be recovered at some resolution K with K+1 = O(n^(3/4)).
The three maps in RecordRestriction are arbitrary real linear maps. -/
def UniformVertexScale : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, 0 < n → ∃ K : ℕ, (K + 1) ^ 4 ≤ C * n ^ 3 ∧
    RecordRestriction (recordMatMul n) (resolvedVertex K)

/-- A control with independent multiplication channels and no dynamics. -/
def UniformChannelScale : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, 0 < n → ∃ K : ℕ, (K + 1) ^ 4 ≤ C * n ^ 3 ∧
    RecordRestriction (recordMatMul n) (channelProduct (Fin (retainedCount K)))

/-- Rounding up the cube root of the required rank costs a bounded factor. -/
theorem channel_cutoff_exists (d : ℕ) (hd : 0 < d) :
    ∃ K : ℕ, d ≤ retainedCount K ∧ (K + 1) ^ 3 ≤ 1728 * d := by
  have enough : ∃ j : ℕ, d ≤ j ^ 3 :=
    ⟨d, Nat.le_self_pow (by decide : 3 ≠ 0) d⟩
  let j := Nat.find enough
  have fits : d ≤ j ^ 3 := Nat.find_spec enough
  have hj : 0 < j := Nat.pos_of_ne_zero (by
    intro hz
    rw [hz] at fits
    simp at fits
    omega)
  have small : j ^ 3 ≤ 8 * d := by
    by_cases h : j = 1
    · rw [h]
      omega
    have prev : j - 1 < j := by omega
    have hprev : (j - 1) ^ 3 < d := Nat.lt_of_not_ge (Nat.find_min enough prev)
    calc
      _ ≤ (2 * (j - 1)) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      _ = 8 * (j - 1) ^ 3 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hprev.le
  refine ⟨4 * j + 1, fits.trans ?_, ?_⟩
  · unfold retainedCount
    rw [pow_succ, sq]
    exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
  · calc
      _ ≤ (6 * j) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      _ = 216 * j ^ 3 := by ring
      _ ≤ 216 * (8 * d) := Nat.mul_le_mul_left _ small
      _ = _ := by ring

/-- The independent channels suffice if ordinary rank meets its endpoint. -/
theorem MatrixRankEndpoint.channels (h : MatrixRankEndpoint) : UniformChannelScale := by
  obtain ⟨C, hC⟩ := h
  refine ⟨1728 ^ 4 * C + 1, fun n hn => ?_⟩
  obtain ⟨K, fits, size⟩ := channel_cutoff_exists _ (hn.trans_le (matrix_side_le_rank n))
  refine ⟨K, ?_, (record_rank_le_iff _ _).mp fits⟩
  have hc : 1728 ^ 4 * C ≤ (1728 ^ 4 * C + 1) ^ 3 :=
    (Nat.le_succ _).trans (Nat.le_self_pow (by decide : 3 ≠ 0) _)
  apply le_of_not_gt
  intro bad
  have strict := Nat.pow_lt_pow_left bad (by decide : 3 ≠ 0)
  refine strict.not_ge ?_
  calc
    _ = ((K + 1) ^ 3) ^ 4 := by ring
    _ ≤ (1728 * recordMatrixRank n) ^ 4 := Nat.pow_le_pow_left size _
    _ = 1728 ^ 4 * recordMatrixRank n ^ 4 := mul_pow _ _ _
    _ ≤ 1728 ^ 4 * (C * n ^ 9) := Nat.mul_le_mul_left _ (hC n hn)
    _ = 1728 ^ 4 * C * (n ^ 3) ^ 3 := by ring
    _ ≤ (1728 ^ 4 * C + 1) ^ 3 * (n ^ 3) ^ 3 := Nat.mul_le_mul_right _ hc
    _ = _ := (mul_pow _ _ _).symm

theorem UniformChannelScale.vertex (h : UniformChannelScale) : UniformVertexScale := by
  obtain ⟨C, hC⟩ := h
  refine ⟨C, fun n hn => ?_⟩
  obtain ⟨K, size, fits⟩ := hC n hn
  exact ⟨K, size, record_restriction_trans fits (record_finite_bounds K).1⟩

/-- A uniform cutoff would supply the endpoint bound, by the finite upper scheme. -/
theorem UniformVertexScale.rank (h : UniformVertexScale) : MatrixRankEndpoint := by
  obtain ⟨C, hC⟩ := h
  refine ⟨162 ^ 4 * C ^ 3, fun n hn => ?_⟩
  obtain ⟨K, size, fits⟩ := hC n hn
  have r : recordMatrixRank n ≤ 6 * (3 * K + 1) ^ 3 :=
    (record_rank_le_iff _ _).mpr (record_restriction_trans fits (record_finite_bounds K).2)
  calc
    _ ≤ (6 * (3 * (K + 1)) ^ 3) ^ 4 :=
      Nat.pow_le_pow_left (r.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))) _
    _ = 162 ^ 4 * ((K + 1) ^ 4) ^ 3 := by ring
    _ ≤ 162 ^ 4 * (C * n ^ 3) ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left size _)
    _ = _ := by ring

/-- Exact criterion for the real symmetric, divergence-free finite Fourier vertex. -/
theorem uniform_vertex_iff_rank_endpoint : UniformVertexScale ↔ MatrixRankEndpoint :=
  ⟨UniformVertexScale.rank, fun h => h.channels.vertex⟩

/-- The unrestricted test gives the same answer on a bank of independent channels. -/
theorem uniform_vertex_iff_channels : UniformVertexScale ↔ UniformChannelScale :=
  ⟨fun h => h.rank.channels, UniformChannelScale.vertex⟩

end Whole
