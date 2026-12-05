import Unification.PrimeGasControl

/-! # The thermal clock close to a simple pole

The normalized complex partition value is the Fourier transform of the Gibbs
energy weights in the convergence half-plane. A simple pole at one fixes its
limit on the time scale β − 1. The result uses the pole residue for the ordinary
gas and for the gas carrying the finite 27-state factor. -/

namespace Unification.CriticalClockLimit

open Complex Filter
open scoped Topology

/-- Partition value at imaginary time offset t, normalized by its real-temperature value. -/
noncomputable def clock (Z : ℂ → ℂ) (β t : ℝ) : ℂ := Z ((β : ℂ) + t * I) / Z β

private theorem ray_limit {z : ℂ} (hz : z ≠ 0) :
    Tendsto (fun ε : ℝ => 1 + (ε : ℂ) * z) (𝓝[>] 0) (𝓝[≠] 1) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have h : Continuous (fun x : ℝ => (1 : ℂ) + x * z) := by fun_prop
    have h₀ : ContinuousAt (fun x : ℝ => (1 : ℂ) + x * z) 0 := h.continuousAt
    simpa using h₀.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    have he : (ε : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Set.mem_Ioi.mp hε).ne'
    simpa using mul_ne_zero he hz

private theorem scaled_partition {Z : ℂ → ℂ} {A z : ℂ}
    (h : Tendsto (fun s => (s - 1) * Z s) (𝓝[≠] 1) (𝓝 A)) (hz : z ≠ 0) :
    Tendsto (fun ε : ℝ => (ε : ℂ) * Z (1 + ε*z)) (𝓝[>] 0) (𝓝 (A/z)) := by
  apply ((h.comp (ray_limit hz)).div_const z).congr
  intro ε
  simp only [Function.comp_apply, add_sub_cancel_left]
  field_simp

private theorem vertical_ne_zero (τ : ℝ) : 1 + (τ : ℂ) * I ≠ 0 := by
  intro he
  have := congrArg Complex.re he
  simp at this

/-- The normalized scaling law depends only on a nonzero simple-pole residue. -/
theorem rescaled_of_residue {Z : ℂ → ℂ} {A : ℂ}
    (h : Tendsto (fun s => (s - 1) * Z s) (𝓝[≠] 1) (𝓝 A)) (hA : A ≠ 0) (τ : ℝ) :
    Tendsto (fun ε : ℝ => clock Z (1 + ε) (τ*ε)) (𝓝[>] 0)
      (𝓝 (1 / (1 + (τ : ℂ) * I))) := by
  let z : ℂ := 1 + (τ : ℂ) * I
  have hz : z ≠ 0 := vertical_ne_zero τ
  have hbase : Tendsto (fun ε : ℝ => (ε : ℂ)*Z (1+ε)) (𝓝[>] 0) (𝓝 A) := by
    simpa using scaled_partition h (one_ne_zero : (1 : ℂ) ≠ 0)
  have hclock := (scaled_partition h hz).div hbase hA
  have hr : A/z/A = 1/z := by field_simp
  rw [hr] at hclock
  apply hclock.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have he : (ε : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Set.mem_Ioi.mp hε).ne'
  change ((ε : ℂ) * Z (1 + ε*z)) / ((ε : ℂ) * Z (1+ε)) = _
  rw [mul_div_mul_left _ _ he]
  unfold clock z
  push_cast
  congr 2
  ring

theorem ordinary_rescaled (τ : ℝ) :
    Tendsto (fun ε : ℝ => clock riemannZeta (1 + ε) (τ*ε)) (𝓝[>] 0)
      (𝓝 (1 / (1 + (τ : ℂ) * I))) :=
  rescaled_of_residue riemannZeta_residue_one one_ne_zero τ

theorem control_rescaled (τ : ℝ) :
    Tendsto (fun ε : ℝ => clock PrimeGasControl.productZeta (1 + ε) (τ*ε)) (𝓝[>] 0)
      (𝓝 (1 / (1 + (τ : ℂ) * I))) :=
  rescaled_of_residue PrimeGasControl.product_residue_one (by norm_num) τ

/-- At a fixed offset where the numerator is continuous the normalized clock vanishes. -/
theorem fixed_of_residue {Z : ℂ → ℂ} {A : ℂ}
    (h : Tendsto (fun s => (s - 1) * Z s) (𝓝[≠] 1) (𝓝 A)) (hA : A ≠ 0) (t : ℝ)
    (hc : ContinuousAt Z (1 + (t : ℂ)*I)) :
    Tendsto (fun ε : ℝ => clock Z (1+ε) t) (𝓝[>] 0) (𝓝 0) := by
  have hbase : Tendsto (fun ε : ℝ => (ε : ℂ)*Z (1+ε)) (𝓝[>] 0) (𝓝 A) := by
    simpa using scaled_partition h (one_ne_zero : (1 : ℂ) ≠ 0)
  have he : Tendsto (fun ε : ℝ => (ε : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    exact continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hs : Tendsto (fun ε : ℝ => (1 + (ε : ℂ)) + t*I) (𝓝[>] 0) (𝓝 (1 + (t : ℂ)*I)) := by
    simpa using (he.const_add 1).add_const ((t : ℂ)*I)
  have hn := he.mul (hc.tendsto.comp hs)
  have hh := hn.div hbase hA
  simp only [zero_mul, zero_div] at hh
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε' : (ε : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Set.mem_Ioi.mp hε).ne'
  change ((ε : ℂ)*Z ((1+ε) + t*I)) / ((ε : ℂ)*Z (1+ε)) = _
  rw [mul_div_mul_left _ _ hε']
  simp [clock]

private theorem fixed_ne_pole {t : ℝ} (ht : t ≠ 0) : (1 + (t : ℂ)*I) ≠ 1 := by
  intro h
  apply ht
  simpa using congrArg Complex.im h

/-- Both partition clocks vanish at each fixed nonzero time as the pole is approached. -/
theorem fixed_clocks {t : ℝ} (ht : t ≠ 0) :
    Tendsto (fun ε : ℝ => clock riemannZeta (1+ε) t) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun ε : ℝ => clock PrimeGasControl.productZeta (1+ε) t) (𝓝[>] 0) (𝓝 0) := by
  have hz := (differentiableAt_riemannZeta (fixed_ne_pole ht)).continuousAt
  have hf : Continuous PrimeGasControl.factor := by
    unfold PrimeGasControl.factor PrimeGasControl.weight
    fun_prop
  exact ⟨fixed_of_residue riemannZeta_residue_one one_ne_zero t hz,
    fixed_of_residue PrimeGasControl.product_residue_one (by norm_num) t (hf.continuousAt.mul hz)⟩

end Unification.CriticalClockLimit

#print axioms Unification.CriticalClockLimit.rescaled_of_residue
#print axioms Unification.CriticalClockLimit.ordinary_rescaled
#print axioms Unification.CriticalClockLimit.control_rescaled
#print axioms Unification.CriticalClockLimit.fixed_of_residue
#print axioms Unification.CriticalClockLimit.fixed_clocks
