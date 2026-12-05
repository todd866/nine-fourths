import Unification.WindingAlias
import Unification.WindingResolution
import Unification.WindingVolume

/-!
# Continuous phase observations and the determinant of a readout

Each observation follows one integer direction in input phase space. The
readout along this circuit may run at variable speed. Its full-turn winding
in each output is prescribed by the corresponding row of the same integer
matrix. A uniform error below one grid step certifies an exact modular alias.
-/

namespace Unification.WindingGrain

open scoped BigOperators NNReal

/-- A direction visible on the input grid whose shifted output phases all
return within a strict `1/p` turns of an integer, at every starting phase. -/
structure Observation {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ) (p : ℕ) where
  direction : Fin d → ℤ
  nonzero_mod : (fun j ↦ (direction j : ZMod p)) ≠ 0
  lift : Fin d → ℝ → ℝ
  continuous : ∀ i, Continuous (lift i)
  winding : ∀ i t, lift i (t + 1) = lift i t + (A.mulVec direction i : ℤ)
  uniform_error : ∀ i t, ∃ k : ℤ,
    |lift i (t + (p : ℝ)⁻¹) - lift i t - k| < (p : ℝ)⁻¹

private theorem hasAlias_of_rows_dvd {d p : ℕ} (A : Matrix (Fin d) (Fin d) ℤ)
    (v : Fin d → ℤ) (hv : (fun j ↦ (v j : ZMod p)) ≠ 0)
    (hrows : ∀ i, (p : ℤ) ∣ A.mulVec v i) : WindingAlias.HasAlias A p := by
  refine ⟨fun j ↦ (v j : ZMod p), hv, ?_⟩
  ext i
  have hzero := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hrows i)
  simpa [Matrix.mulVec, dotProduct, Matrix.map_apply] using hzero

/-- Continuous row observations force the integer winding matrix to have a
nonzero vector in its modular kernel. -/
theorem Observation.hasAlias {d p : ℕ} {A : Matrix (Fin d) (Fin d) ℤ}
    (obs : Observation A p) (hp : 0 < p) : WindingAlias.HasAlias A p :=
  hasAlias_of_rows_dvd A obs.direction obs.nonzero_mod fun i ↦
    WindingResolution.dvd_winding_of_uniform_alias (obs.lift i) (obs.continuous i)
      (A.mulVec obs.direction i) (obs.winding i) hp (obs.uniform_error i)

private theorem determinant_bounds_of_aliases {d : ℕ} (hd : 0 < d)
    (A : Matrix (Fin d) (Fin d) ℤ) (hdet : A.det ≠ 0) (S : Finset ℕ)
    (hprime : ∀ p ∈ S, p.Prime) (halias : ∀ p ∈ S, WindingAlias.HasAlias A p) :
    (∏ p ∈ S, p) ≤ A.det.natAbs ∧
    (A.det : ℝ) ^ 2 ≤ ((∑ i, ∑ j, (A i j : ℝ) ^ 2) / d) ^ d :=
  ⟨WindingAlias.prod_alias_primes_le_natAbs_det A hdet S hprime halias,
   WindingVolume.int_det_sq_le_mean_row_energy_pow hd A⟩

/-- Distinct observed prime aliases lower-bound the absolute winding
determinant. The total squared row gain bounds the same determinant above. -/
theorem determinant_bounds_of_observations {d : ℕ} (hd : 0 < d)
    (A : Matrix (Fin d) (Fin d) ℤ) (hdet : A.det ≠ 0) (S : Finset ℕ)
    (hprime : ∀ p ∈ S, p.Prime) (obs : ∀ p ∈ S, Observation A p) :
    (∏ p ∈ S, p) ≤ A.det.natAbs ∧
    (A.det : ℝ) ^ 2 ≤ ((∑ i, ∑ j, (A i j : ℝ) ^ 2) / d) ^ d :=
  determinant_bounds_of_aliases hd A hdet S hprime fun p hp ↦
    (obs p hp).hasAlias (hprime p hp).pos

/-- Two measured phases in turns, each calibrated modulo one against its
corresponding true phase. `residual` bounds the observed circular separation. -/
structure CalibratedPhasePair (start finish error residual : ℝ) where
  before : ℝ
  after : ℝ
  before_error : ∃ a : ℤ, |start - before - a| ≤ error
  after_error : ∃ b : ℤ, |finish - after - b| ≤ error
  separation : ∃ k : ℤ, |after - before - k| ≤ residual

private theorem true_separation {x y e r : ℝ} (pair : CalibratedPhasePair x y e r) :
    ∃ k : ℤ, |y - x - k| ≤ r + 2 * e := by
  obtain ⟨a, ha⟩ := pair.before_error
  obtain ⟨b, hb⟩ := pair.after_error
  obtain ⟨k, hk⟩ := pair.separation
  refine ⟨b - a + k, ?_⟩
  push_cast
  rw [abs_le] at ha hb hk ⊢
  constructor <;> linarith

/-- Calibrated regular-grid data for one prime and one input direction.
Each grid node supplies a measured phase and its shifted partner. The
winding, Lipschitz constant, and noise bound apply to the same output row. -/
structure GridObservation {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ) (p : ℕ) where
  direction : Fin d → ℤ
  nonzero_mod : (fun j ↦ (direction j : ZMod p)) ≠ 0
  lift : Fin d → ℝ → ℝ
  winding : ∀ i t, lift i (t + 1) = lift i t + (A.mulVec direction i : ℤ)
  steps : ℕ
  steps_pos : 0 < steps
  gain : Fin d → ℝ≥0
  lipschitz : ∀ i, LipschitzWith (gain i) (lift i)
  error : Fin d → ℝ
  residual : Fin d → ℝ
  samples : ∀ (i : Fin d) (j : Set.Icc (0 : ℤ) (steps : ℤ)),
    CalibratedPhasePair (lift i ((j.1 : ℝ) / steps))
      (lift i ((j.1 : ℝ) / steps + (p : ℝ)⁻¹)) (error i) (residual i)
  budget : ∀ i, residual i + 2 * error i + (gain i : ℝ) / steps < (p : ℝ)⁻¹

/-- Calibrated finite measurements certify both bounds directly. Each
endpoint error is paid once, and `gain / steps` bounds the unsampled gap. -/
theorem determinant_bounds_of_grid_observations {d : ℕ} (hd : 0 < d)
    (A : Matrix (Fin d) (Fin d) ℤ) (hdet : A.det ≠ 0) (S : Finset ℕ)
    (hprime : ∀ p ∈ S, p.Prime) (grid : ∀ p ∈ S, GridObservation A p) :
    (∏ p ∈ S, p) ≤ A.det.natAbs ∧
    (A.det : ℝ) ^ 2 ≤ ((∑ i, ∑ j, (A i j : ℝ) ^ 2) / d) ^ d := by
  apply determinant_bounds_of_aliases hd A hdet S hprime
  intro p hp
  let g := grid p hp
  apply hasAlias_of_rows_dvd A g.direction g.nonzero_mod
  intro i
  exact WindingResolution.dvd_winding_of_regular_grid (g.lift i) (g.lipschitz i)
    (A.mulVec g.direction i) (g.winding i) (hprime p hp).pos g.steps_pos
    (g.residual i + 2 * g.error i)
    (fun j hj₀ hj₁ ↦ true_separation (g.samples i ⟨j, hj₀, hj₁⟩)) (g.budget i)

/-- The winding matrix of the two-stage phase mixer at frequencies 49 and 73. -/
def cascade : Matrix (Fin 2) (Fin 2) ℤ := !![2, 3; -1, 6]

/-- Two distinct prime aliases belong to the same readout. Their witnesses
are the second input direction modulo three and the diagonal modulo five.
The product of the alias primes equals the absolute determinant. -/
theorem cascade_prime_aliases :
    WindingAlias.HasAlias cascade 3 ∧ WindingAlias.HasAlias cascade 5 ∧
    cascade.det.natAbs = 15 ∧ (∑ i, ∑ j, cascade i j ^ 2) = 50 := by
  refine ⟨⟨![0, 1], by decide, ?_⟩, ⟨![1, 1], by decide, ?_⟩, ?_, ?_⟩
  · decide
  · decide
  · norm_num [cascade, Matrix.det_fin_two]
  · norm_num [cascade, Fin.sum_univ_two]

#print axioms cascade_prime_aliases
#print axioms determinant_bounds_of_grid_observations
#print axioms Observation.hasAlias
#print axioms determinant_bounds_of_observations

end Unification.WindingGrain
