import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-! # Dilation of even and odd real Taylor jets

In the real place sector the scale coordinate is continuous and positive.
Normalized dilation preserves the half-line square integral. Its action on
the first N even or odd Taylor coefficients is finite dimensional. The
polynomials below represent Taylor data at zero; the norm identity applies
to the underlying square-integrable signals. -/

namespace Unification.ClockScaleJets

open Real Filter MeasureTheory Set
open scoped BigOperators Topology

/-- Half-line dilation by exp(−u), normalized in Lebesgue square norm. -/
noncomputable def dilate (u : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  exp (-u/2) * f (exp (-u) * x)

theorem square_integral_dilate (u : ℝ) (f : ℝ → ℝ) :
    ∫ x in Ioi (0 : ℝ), (dilate u f x)^2 = ∫ x in Ioi (0 : ℝ), (f x)^2 := by
  have hsq : exp (-u/2)^2 = exp (-u) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  simp only [dilate, mul_pow, hsq]
  rw [integral_const_mul]
  simpa only [mul_zero, smul_eq_mul] using
    integral_comp_mul_left_Ioi' (fun x => (f x)^2) 0 (Real.exp_pos (-u))

/-- The factor for a Taylor coefficient of degree n. -/
noncomputable def response (u : ℝ) (n : ℕ) : ℝ := exp (-((n : ℝ) + 1/2)*u)

theorem monomial_dilate (u : ℝ) (n : ℕ) (x : ℝ) :
    dilate u (fun y => y^n) x = response u n * x^n := by
  change exp (-u/2) * (exp (-u)*x)^n = exp (-((n : ℝ) + 1/2)*u) * x^n
  rw [mul_pow, ← mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add]
  congr 2
  ring

/-- The direct infinitesimal rate on the j-th even coefficient is 2j + 1/2. -/
theorem even_generator (j : ℕ) (x : ℝ) :
    HasDerivAt (fun u => dilate u (fun y => y^(2*j)) x)
      (-(2*(j : ℝ) + 1/2) * x^(2*j)) 0 := by
  simp only [monomial_dilate, response, Nat.cast_mul, Nat.cast_ofNat]
  simpa using (((hasDerivAt_id (0 : ℝ)).const_mul (-(2*(j : ℝ) + 1/2))).exp.mul_const (x^(2*j)))

/-- Parity p=0 selects even powers, p=1 selects odd powers. -/
def evalJet {N : ℕ} (p : ℕ) (c : Fin N → ℝ) (x : ℝ) : ℝ :=
  ∑ j, c j * x^(2*j.val + p)

noncomputable def jetMatrix (N p : ℕ) (u : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal (fun j => response u (2*j.val + p))

/-- The diagonal matrix acts on coefficients exactly as the dilation acts on polynomials. -/
theorem jet_action {N : ℕ} (p : ℕ) (c : Fin N → ℝ) (u x : ℝ) :
    dilate u (evalJet p c) x = evalJet p ((jetMatrix N p u).mulVec c) x := by
  unfold dilate evalJet
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [jetMatrix, Matrix.mulVec_diagonal]
  have h := monomial_dilate u (2*j.val+p) x
  unfold dilate at h
  linear_combination c j * h

theorem trace_geometric (N p : ℕ) (u : ℝ) :
    (jetMatrix N p u).trace = response u p * ∑ j ∈ Finset.range N, exp (-2*u)^j := by
  rw [jetMatrix, Matrix.trace_diagonal, ← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  unfold response
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  push_cast
  congr 1
  ring

/-- For a positive contraction parameter the finite jet traces converge to the geometric kernel. -/
theorem trace_limit (p : ℕ) {u : ℝ} (hu : 0 < u) :
    Tendsto (fun N => (jetMatrix N p u).trace) atTop
      (𝓝 (response u p / (1-exp (-2*u)))) := by
  have hq : exp (-2*u) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hz := tendsto_pow_atTop_nhds_zero_of_lt_one (exp_pos (-2*u)).le hq
  have h := ((hz.sub_const 1).div_const (exp (-2*u)-1)).const_mul (response u p)
  simp only [zero_sub] at h
  have he : response u p * (-1/(exp (-2*u)-1)) = response u p / (1-exp (-2*u)) := by
    rw [show 1-exp (-2*u) = -(exp (-2*u)-1) by ring, div_neg]
    ring
  rw [he] at h
  simpa only [trace_geometric, geom_sum_eq hq.ne] using h

/-- Even and odd sectors have the same spacing and different lowest degrees. -/
theorem odd_trace_eq (N : ℕ) (u : ℝ) :
    (jetMatrix N 1 u).trace = exp (-u) * (jetMatrix N 0 u).trace := by
  rw [trace_geometric, trace_geometric, ← mul_assoc]
  congr 1
  unfold response
  rw [← Real.exp_add]
  push_cast
  congr 1
  ring

/-- The Gaussian trace on the full integer lattice, including its zero mode. -/
noncomputable def gaussianTheta (x : ℝ) : ℝ :=
  ∑' n : ℤ, exp (-π * x^2 * (n : ℝ)^2)

/-- Gaussian Poisson summation gives reciprocal symmetry in the lattice length x. -/
theorem gaussian_reciprocal {x : ℝ} (hx : 0 < x) :
    gaussianTheta x = gaussianTheta (1/x) / x := by
  unfold gaussianTheta
  rw [Real.tsum_exp_neg_mul_int_sq (a := x^2) (sq_pos_of_pos hx),
    ← Real.sqrt_eq_rpow, Real.sqrt_sq hx.le]
  rw [show -π / x^2 = -π * (1/x)^2 by field_simp]
  ring

/-- Reciprocal scales with weights 1 and b flank an arbitrary central weight c. -/
noncomputable def threeScaleTrace (θ : ℝ → ℝ) (b c x : ℝ) : ℝ := θ (x/b) + c*θ x + b*θ (b*x)

theorem three_scale_reciprocal {θ : ℝ → ℝ} (hθ : ∀ x > 0, θ x = θ (1/x) / x)
    {b : ℝ} (hb : 0 < b) (c : ℝ) {x : ℝ} (hx : 0 < x) :
    threeScaleTrace θ b c x = threeScaleTrace θ b c (1/x) / x := by
  unfold threeScaleTrace
  rw [hθ (x/b) (div_pos hx hb), hθ x hx, hθ (b*x) (mul_pos hb hx)]
  rw [show 1/(x/b) = b*(1/x) by field_simp,
    show 1/(b*x) = (1/x)/b by field_simp]
  field_simp [hx.ne', hb.ne']
  ring

/-- The full Gaussian trace with the 1, 10, 16 sector multiplicities is self-reciprocal. -/
theorem dressed_gaussian_reciprocal {x : ℝ} (hx : 0 < x) :
    threeScaleTrace gaussianTheta 16 10 x = threeScaleTrace gaussianTheta 16 10 (1/x) / x :=
  three_scale_reciprocal (fun _ h => gaussian_reciprocal h) (by norm_num) 10 hx

/-- Rescaling 1, 16, 256 by b pairs the two outer scales as reciprocals exactly at b=16. -/
theorem unique_reciprocal_center {b : ℝ} (hb : 0 < b) :
    (1/b)*(256/b) = 1 ↔ b = 16 := by
  constructor
  · intro h
    field_simp [hb.ne'] at h
    have hp : (b-16)*(b+16) = 0 := by nlinarith
    rcases mul_eq_zero.mp hp with h₁ | h₁ <;> linarith
  · rintro rfl
    norm_num

end Unification.ClockScaleJets

#print axioms Unification.ClockScaleJets.square_integral_dilate
#print axioms Unification.ClockScaleJets.monomial_dilate
#print axioms Unification.ClockScaleJets.even_generator
#print axioms Unification.ClockScaleJets.jet_action
#print axioms Unification.ClockScaleJets.trace_geometric
#print axioms Unification.ClockScaleJets.trace_limit
#print axioms Unification.ClockScaleJets.odd_trace_eq
#print axioms Unification.ClockScaleJets.gaussian_reciprocal
#print axioms Unification.ClockScaleJets.three_scale_reciprocal
#print axioms Unification.ClockScaleJets.dressed_gaussian_reciprocal
#print axioms Unification.ClockScaleJets.unique_reciprocal_center
