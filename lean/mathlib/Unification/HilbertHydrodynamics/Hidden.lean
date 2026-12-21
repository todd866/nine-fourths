import Unification.HilbertHydrodynamics.ContinuityObstruction

/-!
# What a fixed Fourier projection can miss

A six-mode real solenoidal field can have zero resolved coefficients,
fixed total energy, and arbitrarily large derivative coefficients. This is
a sequence of snapshots. A trajectory through the snapshots would need
independent estimates on nonlinear transfer, viscosity and forcing.
-/

noncomputable section
namespace HilbertSpine.Hidden

open Filter Unification Unification.Triads Unification.InfiniteWhole
open Unification.RecordAnomaly Unification.OnsagerFlux
open scoped Topology

theorem block_cut_zero (v : SolenoidalRealSpace witnessTrunc) {N t : ℕ}
    (hN : N < 3 ^ t) : cut N (sol (block v t)) = 0 := by
  have hn : (N : ℤ) < 3 ^ t := by exact_mod_cast hN
  apply lp.ext
  funext k
  apply PiLp.ext
  intro j
  change coeff (cut N (sol (block v t))) k j = 0
  rw [cut_coeff]
  split
  · rename_i hk
    have hmem : k ∉ witnessK.image (scaleWave ((3 : ℤ) ^ t)) := by
      intro hx
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hx
      have h0 := mem_cubeFinset.mp hk 0
      have h1 := mem_cubeFinset.mp hk 1
      simp only [witnessK, Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
        norm_num [scaleWave, k1p, k1m, k2p, k2m, k3p, k3m] at h0 h1 <;> omega
    change scaledField t (embedFullMode witnessTrunc v.val) k j = 0
    rw [scaledField_apply_of_not_mem t _ hmem]
    rfl
  · rfl

def v : SolenoidalRealSpace witnessTrunc :=
  ⟨stretchWitness witnessTrunc, stretchWitness_isIncomp _, stretchWitness_isReal _⟩

/-- Magnitude of the (i,j) Fourier derivative coefficient, with spatial
period 2π. An unbounded single coefficient precludes a uniform H¹ bound. -/
def derivative (u : Field) (k : Wave) (i j : Fin 3) : ℝ :=
  |(k i : ℝ)| * ‖coeff u k j‖

theorem high_gradient (t : ℕ) :
    derivative (sol (block v t)) (scaleWave ((3 : ℤ)^t) k1p) 0 1 = (3 : ℝ)^t := by
  have hm : k1p ∈ witnessK := by simp [witnessK]
  have hv : k1p ∈ witnessTrunc.K := hm
  have he : coeff (sol (block v t)) (scaleWave ((3 : ℤ)^t) k1p) 1 = 1 := by
    change scaledField t (embedFullMode witnessTrunc v.val) (scaleWave ((3 : ℤ)^t) k1p) 1 = 1
    rw [scaledField_apply_scaleWave _ _ hm, embedFullMode_apply, dite_eq_left hv]
    simp [v, stretchWitness, stretchWitnessVal]
  rw [derivative, he, norm_one, mul_one]
  simp [scaleWave, k1p]

/-- No fixed detector and energy bound control even one moving derivative
coefficient uniformly. The witness is in the physical finite core. -/
theorem blind (N : ℕ) (M : ℝ) :
    ∃ (u : Field) (k : Wave), physical u ∧ cut N u = 0 ∧
      ‖u‖ ^ 2 = ‖sol (block v 0)‖ ^ 2 ∧ M < derivative u k 0 1 := by
  have hg := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 3)
  obtain ⟨t, ht⟩ := (hg.eventually (eventually_gt_atTop (max (N : ℝ) M))).exists
  have hn : N < (3 : ℕ)^t := by exact_mod_cast (lt_of_le_of_lt (le_max_left _ _) ht)
  exact ⟨_, scaleWave ((3 : ℤ)^t) k1p, sol_physical (block v t), block_cut_zero v hn,
    (block_energy v t).trans (block_energy v 0).symm,
    by rw [high_gradient]; exact lt_of_le_of_lt (le_max_right _ _) ht⟩

/-- If stage n holds this derivative throughout a duration of at least
4^(-(n+1)), its contribution to the time integral of squared gradients
is at least (9/4)^n / 4. This is conditional on the duration and on
occupation throughout it. It does not follow from a single snapshot. -/
theorem load (n : ℕ) {dt : ℝ} (h : (1/4 : ℝ)^(n+1) ≤ dt) :
    (9/4 : ℝ)^n / 4 ≤
      dt * derivative (sol (block v n)) (scaleWave ((3 : ℤ)^n) k1p) 0 1 ^ 2 := by
  rw [high_gradient]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h (sq_nonneg _))
  rw [pow_succ, ← pow_mul, mul_comm n, pow_mul]
  rw [mul_right_comm, ← mul_pow]
  norm_num
  ring

/-- The unit-height block cannot stay occupied at every such stage in a
model with finite integrated squared gradient. The variable D can be the
full stage integral, with all other frequency contributions included. -/
theorem no_finite_budget (dt D : ℕ → ℝ)
    (ht : ∀ n, (1/4 : ℝ)^(n+1) ≤ dt n)
    (hd : ∀ n, dt n * derivative (sol (block v n))
      (scaleWave ((3 : ℤ)^n) k1p) 0 1 ^ 2 ≤ D n) :
    ¬ Summable D := by
  intro hs
  obtain ⟨n, hn⟩ := (hs.tendsto_atTop_zero.eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/4))).exists
  have he := (load n (ht n)).trans (hd n)
  have hpow : (1 : ℝ) ≤ (9/4 : ℝ)^n := one_le_pow₀ (by norm_num)
  linarith

end HilbertSpine.Hidden

#print axioms HilbertSpine.Hidden.block_cut_zero
#print axioms HilbertSpine.Hidden.high_gradient
#print axioms HilbertSpine.Hidden.blind
#print axioms HilbertSpine.Hidden.load
#print axioms HilbertSpine.Hidden.no_finite_budget
