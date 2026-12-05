import Unification.TimeRecordWeights

/-! # Work from swapping two energy levels of the clock gas

The inputs are the diagonal populations of a prepared state in an energy
basis. A swap exchanges one lower basis state with the single upper state;
all other sectors cancel from the energy difference. Averaging uniformly
over possible lower labels uses only level masses. Each swap acts on a fresh
copy of the same state and leaves the Hamiltonian unchanged at the end.

The support trace on a cyclic subspace is a spectral readout. The work test
applies if its weights are realized as populations of a physical preparation
in the full microscopic space. -/

namespace Unification.ClockPassivity

open scoped BigOperators

/-- Contribution of the two energy blocks to the mean energy. -/
noncomputable def blockEnergy {d : ℕ} (lo hi : ℝ) (p : Fin d → ℝ) (q : ℝ) : ℝ :=
  lo * (∑ i, p i) + hi * q

/-- Initial energy less final energy under a transposition.
Positive values mean work is extracted from the preparation. -/
noncomputable def swapWork {d : ℕ} (lo hi : ℝ) (p : Fin d → ℝ) (q : ℝ) (i : Fin d) : ℝ :=
  blockEnergy lo hi p q - blockEnergy lo hi (Function.update p i q) (p i)

theorem swapWork_eq {d : ℕ} (lo hi : ℝ) (p : Fin d → ℝ) (q : ℝ) (i : Fin d) :
    swapWork lo hi p q i = (hi - lo) * (q - p i) := by
  unfold swapWork blockEnergy
  rw [Finset.sum_update_of_mem (Finset.mem_univ i), Finset.sdiff_singleton_eq_erase,
    ← Finset.add_sum_erase Finset.univ p (Finset.mem_univ i)]
  ring

/-- Mean work for a uniformly chosen swap, each on the initial preparation. -/
noncomputable def meanSwapWork {d : ℕ} (lo hi : ℝ) (p : Fin d → ℝ) (q : ℝ) : ℝ :=
  (∑ i, swapWork lo hi p q i) / d

theorem meanSwapWork_eq {d : ℕ} (hd : 0 < d) (lo hi : ℝ) (p : Fin d → ℝ) (q : ℝ) :
    meanSwapWork lo hi p q = (hi - lo) * (q - (∑ i, p i) / d) := by
  unfold meanSwapWork
  simp_rw [swapWork_eq]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  field_simp

/-- A positive mean exposes at least one individual work-extracting swap. -/
theorem exists_swap_of_positive_mean {d : ℕ} {lo hi q : ℝ} {p : Fin d → ℝ}
    (h : 0 < meanSwapWork lo hi p q) : ∃ i, 0 < swapWork lo hi p q i := by
  by_contra! hnonpos
  exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg
    (Finset.sum_nonpos fun i _ => hnonpos i) (Nat.cast_nonneg d))) h

theorem dressed_block_sizes :
    TimeRecordWeights.full 16 = 11 ∧ TimeRecordWeights.full 24 = 1 ∧
      TimeRecordWeights.full 256 = 27 ∧ TimeRecordWeights.full 257 = 1 := by
  simp only [TimeRecordWeights.full_pos (n := 16) (by decide),
    TimeRecordWeights.full_pos (n := 24) (by decide),
    TimeRecordWeights.full_pos (n := 256) (by decide),
    TimeRecordWeights.full_pos (n := 257) (by decide)]
  decide

/-- Bare Gibbs energy masses at inverse temperature two yield positive work
in the dressed gas for any allocation of the lower mass. -/
theorem bare_sixteen_swap_positive (C : ℝ) (hC : 0 < C) (p : Fin 11 → ℝ)
    (hp : ∑ i, p i = C / 16 ^ 2) :
    0 < meanSwapWork (Real.log 16) (Real.log 24) p (C / 24 ^ 2) := by
  rw [meanSwapWork_eq (by decide), hp]
  apply mul_pos (sub_pos.mpr (Real.log_lt_log (by norm_num) (by norm_num)))
  norm_num [div_eq_mul_inv]
  linarith

/-- Under the full Gibbs preparation each of the eleven lower states has
mass C/16². Every individual swap requires positive work input. -/
theorem gibbs_sixteen_swap_negative (C : ℝ) (hC : 0 < C) (i : Fin 11) :
    swapWork (Real.log 16) (Real.log 24) (fun _ => C / 16 ^ 2) (C / 24 ^ 2) i < 0 := by
  rw [swapWork_eq]
  apply mul_neg_of_pos_of_neg (sub_pos.mpr (Real.log_lt_log (by norm_num) (by norm_num)))
  norm_num [div_eq_mul_inv]
  linarith

/-- The uniform swap protocol therefore distinguishes the two preparations
by the sign of its mean work, even with no knowledge of the lower label. -/
theorem gibbs_sixteen_mean_negative (C : ℝ) (hC : 0 < C) :
    meanSwapWork (Real.log 16) (Real.log 24) (fun _ : Fin 11 => C / 16 ^ 2) (C / 24 ^ 2) < 0 := by
  unfold meanSwapWork
  apply div_neg_of_neg_of_pos _ (by positivity)
  exact Finset.sum_neg (fun i _ => gibbs_sixteen_swap_negative C hC i) Finset.univ_nonempty

/-- A second population-inversion witness uses neighbouring integer labels. -/
theorem bare_adjacent_swap_positive (C : ℝ) (hC : 0 < C) (p : Fin 27 → ℝ)
    (hp : ∑ i, p i = C / 256 ^ 2) :
    0 < meanSwapWork (Real.log 256) (Real.log 257) p (C / 257 ^ 2) := by
  rw [meanSwapWork_eq (by decide), hp]
  apply mul_pos (sub_pos.mpr (Real.log_lt_log (by norm_num) (by norm_num)))
  norm_num [div_eq_mul_inv]
  linarith

end Unification.ClockPassivity
