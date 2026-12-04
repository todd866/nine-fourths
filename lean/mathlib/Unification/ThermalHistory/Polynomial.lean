import Mathlib.Algebra.Polynomial.Module.Basic
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Tactic

namespace Unification.CosmologicalThermalMemory

open Polynomial PolynomialModule
open scoped Polynomial
open Filter Topology

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The impulse reads one scalar and injects one vector, followed by a
wavenumber-independent propagator to the next impulse or observation. -/
structure ThermalEpisode (E : Type*) [AddCommGroup E] [Module ℝ E] where
  readout : E →ₗ[ℝ] ℝ
  injection : E
  propagate : E →ₗ[ℝ] E

namespace ThermalEpisode

def response (s : ThermalEpisode E) : E := s.propagate s.injection

noncomputable def update (s : ThermalEpisode E) (q : ℝ) (x : E) : E :=
  s.propagate (x + (q * s.readout x) • s.injection)

noncomputable def polynomialUpdate (s : ThermalEpisode E) (p : PolynomialModule ℝ E) :
    PolynomialModule ℝ E :=
  PolynomialModule.map ℝ s.propagate p +
    (X : ℝ[X]) • PolynomialModule.map ℝ (s.readout.smulRight s.response) p

theorem evaluate_update (s : ThermalEpisode E) (p : PolynomialModule ℝ E) (q : ℝ) :
    PolynomialModule.eval q (s.polynomialUpdate p) = s.update q (PolynomialModule.eval q p) := by
  simp [polynomialUpdate, update, response, smul_smul]

private theorem coeff_update_succ (s : ThermalEpisode E) (p : PolynomialModule ℝ E) (n : ℕ) :
    (s.polynomialUpdate p).coeff (n+1) =
      s.propagate (p.coeff (n+1)) + s.readout (p.coeff n) • s.response := by
  change s.propagate (p.coeff (n+1)) +
    ((monomial 1 (1 : ℝ)) • PolynomialModule.map ℝ (s.readout.smulRight s.response) p).coeff (n+1) = _
  rw [PolynomialModule.monomial_smul_apply]
  simp
  rfl

variable (s : ℕ → ThermalEpisode E) (x : E)

/-- State polynomial after the first m chronological episodes, with variable q = k². -/
noncomputable def trajectory : ℕ → PolynomialModule ℝ E
  | 0 => PolynomialModule.single ℝ 0 x
  | m+1 => (s m).polynomialUpdate (trajectory m)

theorem evaluate_trajectory (m : ℕ) (q : ℝ) :
    PolynomialModule.eval q (trajectory s x (m+1)) =
    (s m).update q (PolynomialModule.eval q (trajectory s x m)) :=
  evaluate_update ..

theorem coeff_above (m j : ℕ) (h : m < j) : (trajectory s x m).coeff j = 0 := by
  induction m generalizing j with
  | zero => simp [trajectory, Nat.ne_of_lt h]
  | succ m ih =>
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    rw [trajectory, coeff_update_succ, ih (j+1) (by omega), ih j (by omega)]
    simp

/-- The initial excitation and the readout transmitted between each adjacent pair. -/
noncomputable def chainAmplitude : ℕ → ℝ
  | 0 => (s 0).readout x
  | j+1 => chainAmplitude j * (s (j+1)).readout (s j).response

/-- The top power after m+1 episodes has exactly the response of the last episode. -/
theorem top_coefficient (m : ℕ) :
    (trajectory s x (m+1)).coeff (m+1) = chainAmplitude s x m • (s m).response := by
  induction m with
  | zero => simp [trajectory, coeff_update_succ, chainAmplitude]
  | succ m ih =>
    rw [trajectory, coeff_update_succ, coeff_above s x _ _ (by omega), ih]
    simp [chainAmplitude]

theorem chainAmplitude_ne_zero (m : ℕ) (initial : (s 0).readout x ≠ 0)
    (links : ∀ j < m, (s (j+1)).readout (s j).response ≠ 0) :
    chainAmplitude s x m ≠ 0 := by
  induction m with
  | zero => exact initial
  | succ m ih =>
    exact mul_ne_zero (ih (fun j hj => links j (by omega))) (links m (by omega))

theorem top_coefficient_ne_zero (m : ℕ) (initial : (s 0).readout x ≠ 0)
    (links : ∀ j < m, (s (j+1)).readout (s j).response ≠ 0) (last : (s m).response ≠ 0) :
    (trajectory s x (m+1)).coeff (m+1) ≠ 0 := by
  rw [top_coefficient]
  exact smul_ne_zero (chainAmplitude_ne_zero s x m initial links) last

private noncomputable def observed (L : E →ₗ[ℝ] ℝ) (p : PolynomialModule ℝ E) : ℝ[X] :=
  PolynomialModule.equivPolynomial (PolynomialModule.map ℝ L p)

private theorem eval_observed (L : E →ₗ[ℝ] ℝ) (p : PolynomialModule ℝ E) (q : ℝ) :
    (observed L p).eval q = L (PolynomialModule.eval q p) := by
  induction p using PolynomialModule.induction_linear with
  | zero => simp [observed]
  | add p r hp hr =>
    simpa [observed] using congrArg₂ (· + ·) hp hr
  | single j v => simp [observed, mul_comm]

private theorem normalized_polynomial (p : ℝ[X]) (d : ℕ)
    (above : ∀ j > d, p.coeff j = 0) :
    Tendsto (fun q => p.eval q / q^d) atTop (𝓝 (p.coeff d)) := by
  by_cases hz : p.coeff d = 0
  · have hdeg : p.degree < d := (Polynomial.degree_lt_iff_coeff_zero p d).2 (by
      intro j hj
      rcases eq_or_lt_of_le hj with rfl | h
      · exact hz
      · exact above j h)
    simpa [hz] using
      div_tendsto_atTop_zero_of_degree_lt (P := p) (Q := X ^ d) (by simpa using hdeg)
  · have hdeg := Polynomial.degree_eq_of_le_of_coeff_ne_zero
      (Polynomial.degree_le_of_natDegree_le (Polynomial.natDegree_le_iff_coeff_eq_zero.2 above)) hz
    have hlead : p.leadingCoeff = p.coeff d := by
      rw [Polynomial.leadingCoeff, Polynomial.natDegree_eq_of_degree_eq_some hdeg]
    simpa [hlead] using
      div_tendsto_atTop_leadingCoeff_div_of_degree_eq (P := p) (Q := X ^ d) (by simpa using hdeg)

/-- The scaled response of any scalar observation converges to its last-episode
coefficient. This also covers observations that annihilate the final response. -/
theorem normalized_observation (m : ℕ) (L : E →ₗ[ℝ] ℝ) :
    Tendsto (fun q : ℝ => L (PolynomialModule.eval q (trajectory s x (m+1))) / q^(m+1))
      atTop (𝓝 (chainAmplitude s x m * L (s m).response)) := by
  let p := trajectory s x (m+1)
  have coeff (j : ℕ) : (observed L p).coeff j = L (p.coeff j) := rfl
  have h := normalized_polynomial (observed L p) (m+1) (fun j hj => by
    rw [coeff, coeff_above s x _ _ hj, map_zero])
  simpa only [eval_observed, coeff, p, top_coefficient, _root_.map_smul, smul_eq_mul] using h

/-- For q = k² tending to infinity the ratio of two observed transfers depends
only on the final propagated injection, provided the transmission chain and final
denominator are nonzero. The numerator may vanish. -/
theorem observation_ratio_atTop (m : ℕ) (b c : E →ₗ[ℝ] ℝ)
    (initial : (s 0).readout x ≠ 0)
    (links : ∀ j < m, (s (j+1)).readout (s j).response ≠ 0) (last : c (s m).response ≠ 0) :
    Tendsto (fun q : ℝ => b (PolynomialModule.eval q (trajectory s x (m+1))) /
      c (PolynomialModule.eval q (trajectory s x (m+1)))) atTop (𝓝 (b (s m).response / c (s m).response)) := by
  have ha := chainAmplitude_ne_zero s x m initial links
  have h := (normalized_observation s x m b).div (normalized_observation s x m c) (mul_ne_zero ha last)
  rw [mul_div_mul_left _ _ ha] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with q hq
  exact div_div_div_cancel_right₀ (pow_ne_zero _ hq.ne') _ _

end ThermalEpisode
end Unification.CosmologicalThermalMemory
