import Unification.HilbertHydrodynamics.PrimeSampling

/-!
# Right endpoints on a multiplicative band

The integers N+1 through rN give a mesh of spacing 1/N on (1,r].
The normalization is by N, so the constant function integrates to r−1.
-/

noncomputable section
namespace HilbertSpine.Band
open Filter Topology MeasureTheory Set

def bandSum (r : Nat.Primes) (N : ℕ) (f : ℝ → ℂ) : ℂ :=
  (∑ j ∈ Finset.range ((r.val - 1) * N), f (1 + ((j : ℝ) + 1) / N)) / (N : ℂ)

theorem grid_mem (N : ℕ) {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) :
    Bath.grid N x ∈ Icc (0 : ℝ) 1 := by
  unfold Bath.grid
  refine ⟨by positivity, ?_⟩
  rcases Nat.eq_zero_or_pos N with h | h
  · simp [h]
  rw [div_le_iff₀ (Nat.cast_pos.mpr h : (0 : ℝ) < N), one_mul]
  have hc : ⌈x * (N : ℝ)⌉₊ ≤ N :=
    Nat.ceil_le.mpr (mul_le_of_le_one_left (Nat.cast_nonneg N) hx.2)
  exact_mod_cast hc

/-- Only the values on the closed unit interval need to be continuous.
The ceiling map takes countably many values, so each step integrand is measurable. -/
theorem unit_quadrature {g : ℝ → ℂ} (hg : ContinuousOn g (Icc (0 : ℝ) 1)) :
    Tendsto (fun M : ℕ => (∑ j ∈ Finset.range M, g (((j : ℝ) + 1) / M)) / (M : ℂ))
      atTop (𝓝 (∫ x in (0 : ℝ)..1, g x)) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  rw [intervalIntegral.integral_of_le zero_le_one]
  have lim : Tendsto (fun M : ℕ => ∫ x in Ioc (0 : ℝ) 1, g (Bath.grid M x))
      atTop (𝓝 (∫ x in Ioc (0 : ℝ) 1, g x)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => C)
    · intro M
      have hm : Measurable (fun x => g (Bath.grid M x)) :=
        (measurable_of_countable (fun k : ℕ => g ((k : ℝ) / M))).comp
          (measurable_id.mul_const (M : ℝ)).nat_ceil
      exact hm.aestronglyMeasurable
    · exact integrableOn_const (by simp)
    · intro M
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      exact hC _ (grid_mem M hx)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      have hx' : Tendsto (fun M : ℕ => Bath.grid M x) atTop (𝓝[Icc 0 1] x) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun M => grid_mem M hx⟩
        exact (tendsto_nat_ceil_mul_div_atTop hx.1.le).comp tendsto_natCast_atTop_atTop
      exact (hg x ⟨hx.1.le, hx.2⟩).tendsto.comp hx'
  refine lim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with M hM
  simpa only [Bath.grid, inv_mul_eq_div] using Bath.right_grid g hM

theorem quadrature (r : Nat.Primes) {f : ℝ → ℂ}
    (hf : ContinuousOn f (Icc 1 (r.val : ℝ))) :
    Tendsto (fun N : ℕ => bandSum r N f) atTop (𝓝 (∫ x in (1 : ℝ)..(r.val : ℝ), f x)) := by
  let d := r.val - 1
  have hd : 0 < d := Nat.sub_pos_of_lt r.property.one_lt
  have hend : 1 + (d : ℝ) = (r.val : ℝ) := by
    rw [show d = r.val - 1 from rfl, Nat.cast_sub r.property.one_lt.le, Nat.cast_one]
    ring
  let g := fun x : ℝ => f (1 + (d : ℝ) * x)
  have hg : ContinuousOn g (Icc (0 : ℝ) 1) := by
    apply hf.comp (show ContinuousOn (fun x : ℝ => 1 + (d : ℝ) * x) (Icc 0 1) by fun_prop)
    intro x hx
    exact ⟨le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hx.1),
      (add_le_add le_rfl (mul_le_of_le_one_right (Nat.cast_nonneg _) hx.2)).trans_eq hend⟩
  have grow : Tendsto (fun N : ℕ => d * N) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun N => Nat.le_mul_of_pos_left N hd) tendsto_id
  have scale : (d : ℝ) • (∫ x in (0 : ℝ)..1, g x) = ∫ x in (1 : ℝ)..(r.val : ℝ), f x := by
    unfold g
    rw [intervalIntegral.smul_integral_comp_add_mul, mul_zero, add_zero, mul_one, hend]
  rw [← scale]
  refine (((unit_quadrature hg).comp grow).const_smul (d : ℝ)).congr' ?_
  refine Eventually.of_forall fun N => ?_
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hd'' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have cell (j : ℕ) : g (((j : ℝ) + 1) / ((d * N : ℕ) : ℝ)) = f (1 + ((j : ℝ) + 1) / N) := by
    unfold g
    rw [Nat.cast_mul, ← mul_div_assoc, mul_div_mul_left _ _ hd']
  simp only [Function.comp_apply, cell, Complex.real_smul, Complex.ofReal_natCast, bandSum]
  rw [← mul_div_assoc, Nat.cast_mul, mul_div_mul_left _ _ hd'']

end HilbertSpine.Band

#print axioms HilbertSpine.Band.grid_mem
#print axioms HilbertSpine.Band.unit_quadrature
#print axioms HilbertSpine.Band.quadrature
