import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Sqrt

/-!
# Onset of coherence in the reduced Kuramoto model

The model input is the Ott–Antonsen equation for the magnitude `r` of the order
parameter for a Lorentzian frequency distribution with half-width `γ`. The
definition `rhs` uses Eq. (10) with the frequency scale restored.

For positive `γ`, the nonzero fixed point in `[0, 1]` exists exactly when
`K > 2 * γ` and tends to zero as `K` approaches that threshold from above.
The stability statements give signs of the linearization of this scalar
equation. Mathlib's `HasDerivAt.mul` and `HasDerivAt.pow` compute that
linearization, and `ContinuousAt.sqrt` gives the amplitude limit.

* [Kuramoto (1975), *Self-entrainment of a population of coupled non-linear oscillators*](https://doi.org/10.1007/BFb0013365)
* [Strogatz (2000), *From Kuramoto to Crawford*, Physica D 143, 1–20](https://www.sciencedirect.com/science/article/pii/S0167278900000944)
* [Ott and Antonsen (2008), Chaos 18, 037113](https://doi.org/10.1063/1.2930766)
-/

namespace Unification.CoherenceOnset

open Filter Set
open scoped Topology

noncomputable section

/-- The Ott–Antonsen radial vector field at coupling `K` and frequency half-width `γ`. -/
def rhs (K γ r : ℝ) : ℝ :=
  -γ * r + (K / 2) * r * (1 - r ^ 2)

/-- The coherent equilibrium amplitude for `2 * γ < K`. -/
def coherentAmplitude (K γ : ℝ) : ℝ :=
  Real.sqrt (1 - 2 * γ / K)

private theorem rhs_factor (K γ r : ℝ) :
    rhs K γ r = r * (-γ + (K / 2) * (1 - r ^ 2)) := by
  unfold rhs
  ring

private theorem coherentRadicand_pos {K γ : ℝ} (hγ : 0 < γ) (hK : 2 * γ < K) :
    0 < 1 - 2 * γ / K := by
  have hKpos : 0 < K := by linarith
  exact sub_pos.mpr ((div_lt_iff₀ hKpos).mpr (by simpa using hK))

/-- The physical fixed points are zero and, above threshold, the coherent amplitude. -/
theorem fixed_points {K γ r : ℝ} (hγ : 0 < γ) :
    (rhs K γ r = 0 ∧ r ∈ Icc 0 1) ↔
      r = 0 ∨ (2 * γ < K ∧ r = coherentAmplitude K γ) := by
  rw [rhs_factor]
  constructor
  · rintro ⟨hzero, hr⟩
    by_cases hrzero : r = 0
    · exact Or.inl hrzero
    have hbalance := (mul_eq_zero.mp hzero).resolve_left hrzero
    have hunit : 0 ≤ 1 - r ^ 2 := by nlinarith [mul_nonneg hr.1 (sub_nonneg.mpr hr.2)]
    have hspread : K * (1 - r ^ 2) = 2 * γ := by linear_combination 2 * hbalance
    have hKpos : 0 < K := pos_of_mul_pos_left (by rw [hspread]; positivity) hunit
    have hK : 2 * γ < K := by
      calc
        2 * γ = K * (1 - r ^ 2) := hspread.symm
        _ < K * 1 := mul_lt_mul_of_pos_left (by linarith [sq_pos_of_ne_zero hrzero]) hKpos
        _ = K := mul_one K
    have hdiv : 1 - r ^ 2 = 2 * γ / K :=
      (eq_div_iff hKpos.ne').mpr (by simpa [mul_comm] using hspread)
    have hsq : 1 - 2 * γ / K = r ^ 2 := by linarith
    exact Or.inr ⟨hK, by rw [coherentAmplitude, hsq, Real.sqrt_sq hr.1]⟩
  · rintro (rfl | ⟨hK, rfl⟩)
    · exact ⟨zero_mul _, ⟨le_rfl, zero_le_one⟩⟩
    have hKpos : 0 < K := by linarith
    have hsquare : coherentAmplitude K γ ^ 2 = 1 - 2 * γ / K :=
      Real.sq_sqrt (coherentRadicand_pos hγ hK).le
    constructor
    · rw [hsquare, sub_sub_cancel]
      have hcancel : K / 2 * (2 * γ / K) = γ := by
        field_simp [hKpos.ne']
      rw [hcancel, neg_add_cancel, mul_zero]
    · refine ⟨Real.sqrt_nonneg _, ?_⟩
      simpa [coherentAmplitude] using
        (Real.sqrt_le_sqrt (sub_le_self 1 (div_nonneg (by positivity) hKpos.le)))

private theorem rhs_hasDerivAt (K γ r : ℝ) :
    HasDerivAt (rhs K γ) (-γ + (K / 2) * (1 - r ^ 2) - K * r ^ 2) r := by
  have h := (hasDerivAt_const_mul (x := r) (-γ)).add
    ((hasDerivAt_const_mul (x := r) (K / 2)).mul (((hasDerivAt_id r).pow 2).const_sub 1))
  refine h.congr_deriv ?_
  norm_num [id]
  ring

/-- The linearization at incoherence is the excess of half the coupling over the spread. -/
theorem incoherent_deriv (K γ : ℝ) : deriv (rhs K γ) 0 = K / 2 - γ := by
  rw [(rhs_hasDerivAt K γ 0).deriv]
  ring

/-- The incoherent equilibrium has negative linearization exactly below threshold. -/
theorem incoherent_stable_iff (K γ : ℝ) :
    deriv (rhs K γ) 0 < 0 ↔ K < 2 * γ := by
  rw [incoherent_deriv]
  constructor <;> intro h <;> linarith

/-- At the coherent equilibrium, only the amplitude-dependent damping term survives. -/
theorem coherent_branch_deriv {K γ : ℝ} (hγ : 0 < γ) (hK : 2 * γ < K) :
    deriv (rhs K γ) (coherentAmplitude K γ) = -K * coherentAmplitude K γ ^ 2 := by
  have hzero := ((fixed_points hγ).mpr (Or.inr ⟨hK, rfl⟩)).1
  have hpositive : 0 < coherentAmplitude K γ := Real.sqrt_pos.mpr (coherentRadicand_pos hγ hK)
  rw [rhs_factor] at hzero
  have hbalance := (mul_eq_zero.mp hzero).resolve_left hpositive.ne'
  rw [(rhs_hasDerivAt K γ _).deriv, hbalance]
  ring

/-- The coherent equilibrium has negative linearization above threshold. -/
theorem coherent_branch_stable {K γ : ℝ} (hγ : 0 < γ) (hK : 2 * γ < K) :
    deriv (rhs K γ) (coherentAmplitude K γ) < 0 := by
  have hKpos : 0 < K := by linarith
  have hpositive : 0 < coherentAmplitude K γ := Real.sqrt_pos.mpr (coherentRadicand_pos hγ hK)
  rw [coherent_branch_deriv hγ hK]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos hKpos) (sq_pos_of_pos hpositive)

/-- The coherent amplitude tends to zero as the coupling approaches threshold from above. -/
theorem onset_continuous {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (fun K => coherentAmplitude K γ) (𝓝[Ioi (2 * γ)] (2 * γ)) (𝓝 0) := by
  have hthreshold : 2 * γ ≠ 0 := by positivity
  have hratio : ContinuousAt (fun K : ℝ => 2 * γ / K) (2 * γ) :=
    continuousAt_const.div continuousAt_id hthreshold
  have hcontinuous : ContinuousAt (fun K => coherentAmplitude K γ) (2 * γ) :=
    (continuousAt_const.sub hratio).sqrt
  simpa only [ContinuousWithinAt, coherentAmplitude, div_self hthreshold, sub_self,
    Real.sqrt_zero] using (hcontinuous.continuousWithinAt (s := Ioi (2 * γ)))

#print axioms fixed_points
#print axioms incoherent_deriv
#print axioms incoherent_stable_iff
#print axioms coherent_branch_deriv
#print axioms coherent_branch_stable
#print axioms onset_continuous

end

end Unification.CoherenceOnset
