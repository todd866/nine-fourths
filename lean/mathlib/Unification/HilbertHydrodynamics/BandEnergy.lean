import Unification.HilbertHydrodynamics.BandLimit

/-!
# Energy in the occupation basis

The band port has the same energy as a unit amplitude of the reference
mode. Its ordinary squared norm tends to zero as the band moves up.
-/

noncomputable section
namespace HilbertSpine.Band
open Filter Topology Unification.Primes

def amplitude (r : Nat.Primes) (m : ℕ) (s : Field) (j : ℕ) : ℂ :=
  (Real.sqrt (modeEnergy r * (band r m).μ j / level r m j) : ℂ) * s j

def bathEnergy (r : Nat.Primes) (m : ℕ) (s : Field) :=
  ∑ j ∈ sites r m, level r m j * ‖amplitude r m s j‖ ^ 2

def population (r : Nat.Primes) (m : ℕ) (s : Field) :=
  ∑ j ∈ sites r m, ‖amplitude r m s j‖ ^ 2

theorem energy_eq (r : Nat.Primes) (m : ℕ) (s : Field) :
    bathEnergy r m s = modeEnergy r * power (band r m) s := by
  unfold bathEnergy power
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hl := level_pos r m j
  have hp := div_pos (mul_pos (modeEnergy_pos r) ((band r m).positive j)) hl
  rw [amplitude, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt hp.le, ← mul_assoc, mul_div_cancel₀ _ hl.ne', mul_assoc]

theorem energy_conserved (r : Nat.Primes) (m : ℕ) (z : ℕ → ℂ) (v : Device) (t : ℕ) :
    modeEnergy r * ‖(run (band r m) z v t).1‖ ^ 2 +
      bathEnergy r m (run (band r m) z v t).2 =
      modeEnergy r * ‖v.1‖ ^ 2 + bathEnergy r m v.2 := by
  rw [energy_eq, energy_eq, ← mul_add, ← mul_add, run_balance]

theorem pulse_energy (r : Nat.Primes) (m a : ℕ) (y : ℂ) :
    bathEnergy r m (pulse (band r m) a y) = modeEnergy r * ‖y‖ ^ 2 := by
  rw [energy_eq, pulse_power]

theorem level_lower (r : Nat.Primes) (m j : ℕ) :
    (m : ℝ) * modeEnergy r ≤ level r m j := by
  have hp : (0:ℝ) < r.val := by exact_mod_cast r.property.pos
  rw [level_eq, modeEnergy, ← Real.log_pow]
  apply Real.log_le_log (pow_pos hp m)
  unfold size
  exact (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans (le_add_of_nonneg_right zero_le_one)

theorem population_bound (r : Nat.Primes) (m : ℕ) (s : Field) :
    (m : ℝ) * population r m s ≤ power (band r m) s := by
  apply (mul_le_mul_iff_right₀ (modeEnergy_pos r)).mp
  rw [← energy_eq, ← mul_assoc, mul_comm (modeEnergy r), population, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  exact mul_le_mul_of_nonneg_right (level_lower r m j) (sq_nonneg _)

theorem population_vanishes (r : Nat.Primes) (a : ℕ) (y : ℂ) :
    Tendsto (fun m => population r m (pulse (band r m) a y)) atTop (𝓝 0) := by
  have lim : Tendsto (fun m : ℕ => ‖y‖ ^ 2 / (m : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (‖y‖ ^ 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
    (Eventually.of_forall fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
  rw [le_div_iff₀ (Nat.cast_pos.mpr hm : (0:ℝ) < m), mul_comm]
  simpa only [pulse_power] using population_bound r m (pulse (band r m) a y)

end HilbertSpine.Band

#print axioms HilbertSpine.Band.energy_eq
#print axioms HilbertSpine.Band.energy_conserved
#print axioms HilbertSpine.Band.pulse_energy
#print axioms HilbertSpine.Band.level_lower
#print axioms HilbertSpine.Band.population_bound
#print axioms HilbertSpine.Band.population_vanishes
