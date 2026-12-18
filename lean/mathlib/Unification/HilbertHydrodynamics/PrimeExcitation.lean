import Unification.HilbertHydrodynamics.UniformReadout

/-!
# A normalized prime clock repeatedly excites the detector

Averaging the complex record against one reference phase recovers its
weighted coefficient, even for an infinite preparation. Thus a normalized
clock cannot be silent. Uniform delay then repeats one nonzero reading
to within half of its magnitude at arbitrarily late samples.
-/

noncomputable section
namespace HilbertSpine.Scattering
open Filter Topology Bath Observation Unification.Primes

def phaseAverage (z : ℂ) (N : ℕ) : ℂ :=
  (∑ k ∈ Finset.range N, z ^ k) / N

theorem phaseAverage_bound {z : ℂ} (hz : ‖z‖ = 1) {N : ℕ} (hN : 0 < N) :
    ‖phaseAverage z N‖ ≤ 1 := by
  rw [phaseAverage, norm_div, Complex.norm_natCast, div_le_iff₀ (by positivity : 0 < (N : ℝ)),
    one_mul]
  exact (norm_sum_le _ _).trans_eq (by simp [norm_pow, hz])

theorem phaseAverage_vanishes {z : ℂ} (hz : ‖z‖ = 1) (hne : z ≠ 1) :
    Tendsto (phaseAverage z) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have bound : Tendsto (fun n : ℕ => (2 / ‖z - 1‖) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.const_div_atTop _
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) bound
  rw [phaseAverage, geom_sum_eq hne, norm_div, norm_div, Complex.norm_natCast]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  simpa [norm_pow, hz, one_add_one_eq_two] using norm_sub_le (z ^ n) (1 : ℂ)

/-- Extract a single prime from the full complex record by demodulation. -/
theorem extract_prime (r q : Nat.Primes) {c : Nat.Primes → ℂ}
    (hc : HasSum (fun p => ‖c p‖ ^ 2) 2) :
    Tendsto (fun N : ℕ => (∑ k ∈ Finset.range N, read r c k / node r q ^ k) / N)
      atTop (𝓝 ((weight q : ℂ) * c q)) := by
  have hq : node r q ≠ 0 := norm_ne_zero_iff.mp (by rw [node_norm]; exact one_ne_zero)
  let f := fun N p => term r c 0 p * phaseAverage (node r p / node r q) N
  let g := fun p => if p = q then term r c 0 p else 0
  have hunit (p) : ‖node r p / node r q‖ = 1 := by simp [node_norm]
  have lim (p) : Tendsto (fun N => f N p) atTop (𝓝 (g p)) := by
    by_cases hp : p = q
    · subst p
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
      have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
      simp [g, f, phaseAverage, div_self hq, div_self hNc]
    · have hne : node r p / node r q ≠ 1 := fun h =>
        hp (separated r ((div_eq_one_iff_eq hq).mp h))
      simpa [f, g, hp] using (phaseAverage_vanishes (hunit p) hne).const_mul (term r c 0 p)
  have dom : ∀ᶠ N in atTop, ∀ p, ‖f N p‖ ≤ ‖term r c 0 p‖ := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN p
    dsimp only [f]
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (phaseAverage_bound (hunit p) hN)
  have h := tendsto_tsum_of_dominated_convergence (f := f) (g := g)
    (readable r hc 0).norm lim dom
  have target : ∑' p, g p = (weight q : ℂ) * c q := by simp [g, term]
  rw [target] at h
  refine h.congr' (Eventually.of_forall fun N => ?_)
  let a := fun k p => term r c k p / node r q ^ k
  have ha (k) : Summable (a k) := (readable r hc k).div_const _
  calc
    (∑' p, f N p) = ∑' p, (∑ k ∈ Finset.range N, a k p) / N := by
      apply tsum_congr
      intro p
      simp only [f, a, term, phaseAverage, pow_zero, mul_one, div_pow, ← mul_div_assoc,
        Finset.mul_sum]
    _ = (∑ k ∈ Finset.range N, read r c k / node r q ^ k) / N := by
      rw [tsum_div_const, Summable.tsum_finsetSum (f := a) (fun k _ => ha k)]
      simp only [a, tsum_div_const, read_eq]

/-- For each fixed normalized preparation a positive threshold is exceeded
arbitrarily late. The threshold may depend on the preparation. -/
theorem excitation (r : Nat.Primes) {c : Nat.Primes → ℂ}
    (hc : HasSum (fun p => ‖c p‖ ^ 2) 2) :
    ∃ b : ℝ, 0 < b ∧ ∀ N : ℕ, ∃ n ≥ N, b < ‖read r c n‖ := by
  have hit : ∃ k, read r c k ≠ 0 := by
    by_contra! silent
    have zero (q : Nat.Primes) : c q = 0 := by
      have h := extract_prime r q hc
      simp only [silent, zero_div, Finset.sum_const_zero] at h
      have hh := tendsto_nhds_unique h tendsto_const_nhds
      exact (mul_eq_zero.mp hh).resolve_left (Complex.ofReal_ne_zero.mpr (weight_pos q).ne')
    have impossible := hc.tsum_eq
    simp [zero] at impossible
  obtain ⟨k, hk⟩ := hit
  have pos := half_pos (norm_pos_iff.mpr hk)
  refine ⟨_, pos, fun N => ?_⟩
  obtain ⟨L, hL, near⟩ := uniform_delay r pos N
  refine ⟨k + L, hL.trans (Nat.le_add_left L k), ?_⟩
  have close := abs_lt.mp ((abs_norm_sub_norm_le _ _).trans_lt (near c hc k))
  linarith

end HilbertSpine.Scattering

#print axioms HilbertSpine.Scattering.phaseAverage_bound
#print axioms HilbertSpine.Scattering.phaseAverage_vanishes
#print axioms HilbertSpine.Scattering.extract_prime
#print axioms HilbertSpine.Scattering.excitation
