import Unification.HilbertHydrodynamics.Bath
import Unification.HilbertHydrodynamics.PhasePotential

/-!
# A spatial readout of the prime occupation limit

Assign the dimensionless spatial lag r/a to the centered prime occupation
amplitude, with positive length a. The modulus and imaginary quadrature
decode the Plummer potential and its acceleration. They converge together
as the cutoff grows, even along converging spatial lags. This does not
identify distance with time, or interchange a limit and a derivative.
The spatial map, phase reference, mass and coupling are inputs.
-/

noncomputable section
namespace HilbertSpine.PrimePotential

open Filter PhasePotential Bath
open scoped Topology

def readPotential (μ a : ℝ) (z : ℂ) := -μ * ‖z‖ / a
def readField (μ a : ℝ) (z : ℂ) := -μ * ‖z‖ * z.im / a^2

/-- The same squared overlap occurs in the temporal signal and the
spatial kernel. The arguments have different physical interpretations. -/
theorem rescale {a : ℝ} (ha : 0 < a) (r : ℝ) :
    signal (r/a) = (a / radius a r)^2 := by
  have h : 0 < a^2+r^2 := by positivity
  have hsq : radius a r ^ 2 = a^2+r^2 := Real.sq_sqrt h.le
  rw [signal, div_pow a, hsq]
  field_simp

/-- Joint convergence to the potential and the signed radial field,
without making any assumption about spatial derivatives of finite cuts. -/
theorem decode (μ : ℝ) {a r : ℝ} (ha : 0 < a)
    {N : ℕ → ℕ} {s : ℕ → ℝ}
    (hN : Tendsto N atTop atTop) (hs : Tendsto s atTop (𝓝 r)) :
    Tendsto (fun n =>
      (readPotential μ a (occupied (N n) (s n / a)),
       readField μ a (occupied (N n) (s n / a)))) atTop
      (𝓝 (potential μ a r, field μ a r)) := by
  have h := occupied_limit hN (hs.div_const a)
  have hD : 0 < radius a r := Real.sqrt_pos.mpr (by positivity)
  have hm : Tendsto (fun n => ‖occupied (N n) (s n / a)‖^2) atTop (𝓝 (signal (r/a))) := by
    have hh := h.norm.pow 2
    rw [evaluate, norm_inv, inv_pow, Complex.sq_norm, Complex.normSq_apply] at hh
    simpa [signal, sq] using hh
  rw [rescale ha] at hm
  have hnorm : Tendsto (fun n => ‖occupied (N n) (s n / a)‖) atTop (𝓝 (a / radius a r)) := by
    simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (div_pos ha hD).le] using hm.sqrt
  have hi : Tendsto (fun n => (occupied (N n) (s n / a)).im) atTop
      (𝓝 (quadrature (r/a))) := (Complex.continuous_im.tendsto _).comp h
  rw [quadrature_eq, rescale ha] at hi
  have hp : -μ * (a / radius a r) / a = potential μ a r := by
    rw [potential, kernel_eq]
    field_simp
  have hf : -μ * (a / radius a r) * (r/a * (a / radius a r)^2) / a^2 = field μ a r := by
    unfold field
    field_simp
  rw [← hp, ← hf]
  exact ((hnorm.const_mul (-μ)).div_const a).prodMk_nhds
    (((hnorm.const_mul (-μ)).mul hi).div_const (a^2))

/-- At every finite positive cutoff, arbitrarily large spatial separations
reproduce the central value along a subsequence. -/
theorem finite_revival (μ : ℝ) {a : ℝ} (ha : 0 < a) {N : ℕ} (hN : 0 < N) :
    ∃ s : ℕ → ℝ, Tendsto s atTop atTop ∧
      Tendsto (fun n => readPotential μ a (occupied N (s n / a))) atTop
        (𝓝 (potential μ a 0)) := by
  obtain ⟨τ, ht, hh⟩ := occupied_recurrence hN
  refine ⟨fun n => τ n * a, ht.atTop_mul_const ha, ?_⟩
  have hn : Tendsto (fun n => ‖occupied N (τ n)‖) atTop (𝓝 1) := by
    simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_one] using hh.sqrt
  simp only [mul_div_cancel_right₀ _ ha.ne', potential, core ha, ← mul_div_assoc, mul_one,
    readPotential]
  simpa only [mul_one] using (hn.const_mul (-μ)).div_const a

end HilbertSpine.PrimePotential

#print axioms HilbertSpine.PrimePotential.rescale
#print axioms HilbertSpine.PrimePotential.decode
#print axioms HilbertSpine.PrimePotential.finite_revival
