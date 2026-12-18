import Unification.EffectiveDimensionOrbits
import Unification.HilbertHydrodynamics.PrimePotential

/-!
# Inferring a local force exponent from the prime occupation signal

At fixed positive core width a, the continuum potential is the Plummer
potential of PhasePotential. Its effective dimension is a logarithmic
force slope. The ambient spatial dimension has not been varied.
-/

noncomputable section
namespace HilbertSpine.OrbitReadout

open Filter Topology Bath PhasePotential
open Unification.OrbitStability Unification.EffectiveDimensionOrbits

def slope (μ a r : ℝ) := -field μ a r
def bend (μ a r : ℝ) := -(μ * (2*r^2-a^2) / radius a r ^ 5)
def localDim (μ a : ℝ) := effectiveDim (slope μ a) (bend μ a)

theorem slope_pos {μ a r : ℝ} (hμ : 0 < μ) (hr : 0 < r) : 0 < slope μ a r := by
  have hR : 0 < radius a r := Real.sqrt_pos.mpr (by positivity)
  unfold slope field
  rw [neg_mul, neg_div, neg_neg]
  exact div_pos (mul_pos hμ hr) (pow_pos hR _)

theorem potential_deriv (μ a : ℝ) : ∀ r, 0 < r →
    HasDerivAt (potential μ a) (slope μ a r) r :=
  fun _ hr => attraction μ (by positivity)

theorem slope_deriv (μ a : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (slope μ a) (bend μ a r) r :=
  (tide μ (show 0 < a^2+r^2 by positivity)).neg

theorem dimension {μ a r : ℝ} (hμ : 0 < μ) (hr : 0 < r) :
    localDim μ a r = 3 * r^2 / (a^2+r^2) := by
  have h : 0 < a^2+r^2 := by positivity
  have hR : 0 < radius a r := Real.sqrt_pos.mpr h
  have ratio : r * bend μ a r / slope μ a r = (a^2-2*r^2) / radius a r ^ 2 := by
    unfold bend slope field
    field_simp
    ring
  rw [localDim, effectiveDim, ratio, show radius a r ^ 2 = a^2+r^2 from Real.sq_sqrt h.le]
  field_simp
  ring

theorem from_overlap {μ a r : ℝ} (hμ : 0 < μ) (ha : 0 < a) (hr : 0 < r) :
    localDim μ a r = 3 * (1 - signal (r/a)) := by
  rw [dimension hμ hr, PrimePotential.rescale ha, div_pow,
    show radius a r ^ 2 = a^2+r^2 from Real.sq_sqrt (by positivity)]
  field_simp
  ring

theorem below_three {μ a r : ℝ} (hμ : 0 < μ) (ha : 0 < a) (hr : 0 < r) :
    0 < localDim μ a r ∧ localDim μ a r < 3 := by
  rw [dimension hμ hr]
  exact ⟨by positivity, (div_lt_iff₀ (by positivity : 0 < a^2+r^2)).mpr
    (by nlinarith [sq_pos_of_pos ha])⟩

/-- In this softened model every positive radius supports a linearly
stable circular orbit for a suitable angular momentum. -/
theorem stable {μ a m r : ℝ} (hμ : 0 < μ) (ha : 0 < a) (hm : 0 < m) (hr : 0 < r) :
    ∃ L : ℝ, 0 < L ∧ IsStableCircularOrbit m L (potential μ a) r ∧
      ∀ᶠ x in 𝓝 r, x ≠ r →
        vEff m L (potential μ a) r < vEff m L (potential μ a) x := by
  have hf := slope_pos (a := a) hμ hr
  obtain ⟨L, hL, hc⟩ := exists_angularMomentum_for_circularOrbit (potential_deriv μ a) hm hr hf
  exact ⟨L, hL, strictLocalMin_at_circularOrbit_of_effectiveDim_lt_four
    (potential_deriv μ a) (slope_deriv μ a hr) hm hf hc
    ((below_three hμ ha hr).2.trans (by norm_num))⟩

def curvature (μ a m L r : ℝ) :=
  deriv (deriv (vEff m L (potential μ a))) r / (slope μ a r / r)

/-- Normalize the radial second derivative by U'(r)/r. -/
theorem radial {μ a m L r : ℝ} (hμ : 0 < μ) (ha : 0 < a) (hm : 0 < m)
    (hc : IsCircularOrbit m L (potential μ a) r) :
    curvature μ a m L r = 1 + 3 * signal (r/a) := by
  have hf := slope_pos (a := a) hμ hc.1
  have he := secondDeriv_at_circularOrbit_eq_effectiveDim
    (potential_deriv μ a) (slope_deriv μ a hc.1) hm hf hc
  have hd : effectiveDim (slope μ a) (bend μ a) r = 3 * (1 - signal (r/a)) :=
    from_overlap hμ ha hc.1
  rw [curvature, he, mul_div_cancel_right₀ _ (div_pos hf hc.1).ne', hd]
  ring

/-- The intensities approach the two continuum diagnostics. No derivative
of a finite-cutoff force occurs in this statement. -/
theorem occupation_limit {μ a m L r : ℝ} (hμ : 0 < μ) (ha : 0 < a) (hm : 0 < m)
    (hc : IsCircularOrbit m L (potential μ a) r) :
    Tendsto (fun N =>
      (3 * (1 - ‖occupied N (r/a)‖ ^ 2), 1 + 3 * ‖occupied N (r/a)‖ ^ 2))
      atTop (𝓝 (localDim μ a r, curvature μ a m L r)) := by
  rw [from_overlap hμ ha hc.1, radial hμ ha hm hc]
  have hs : Tendsto (fun N => ‖occupied N (r/a)‖ ^ 2) atTop (𝓝 (signal (r/a))) :=
    survival _
  exact ((hs.const_sub 1).const_mul 3).prodMk_nhds ((hs.const_mul 3).const_add 1)

end HilbertSpine.OrbitReadout

#print axioms HilbertSpine.OrbitReadout.slope_pos
#print axioms HilbertSpine.OrbitReadout.potential_deriv
#print axioms HilbertSpine.OrbitReadout.slope_deriv
#print axioms HilbertSpine.OrbitReadout.dimension
#print axioms HilbertSpine.OrbitReadout.from_overlap
#print axioms HilbertSpine.OrbitReadout.below_three
#print axioms HilbertSpine.OrbitReadout.stable
#print axioms HilbertSpine.OrbitReadout.radial
#print axioms HilbertSpine.OrbitReadout.occupation_limit
