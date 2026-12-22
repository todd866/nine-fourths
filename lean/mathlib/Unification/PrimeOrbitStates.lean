import Unification.PrimePhaseCycles
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.NumberTheory.LSeries.Dirichlet

/-!
# Fixed Hilbert states for prime-power weights

Use the positive-frequency part, indexed by n = p^m. Other integers
have weight zero. The spectral parameter rotates mode n at log n.
The zero coordinate is inert. No analytic continuation is used here.
-/

noncomputable section
namespace Unification.PrimeOrbitStates

open ArithmeticFunction Primes PrimePhaseCycles
open scoped InnerProductSpace

abbrev State := lp (fun _ : ℕ => ℂ) 2

def weight (σ : ℝ) (n : ℕ) : ℝ := Λ n / (n : ℝ) ^ σ

theorem weight_nonneg (σ : ℝ) (n : ℕ) : 0 ≤ weight σ n :=
  div_nonneg vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)

theorem at_power (σ : ℝ) (p : Nat.Primes) (m : ℕ+) :
    weight σ (p.val ^ (m : ℕ)) =
      modeEnergy p / (p.val : ℝ) ^ (((m : ℕ) : ℝ) * σ) := by
  rw [weight, vonMangoldt_apply_pow m.ne_zero, vonMangoldt_apply_prime p.prop,
    Nat.cast_pow, Real.rpow_natCast_mul (Nat.cast_nonneg _) _ _]
  rfl

/-- The first repetitions alone exclude every σ ≤ 1. -/
theorem prime_test {σ : ℝ}
    (hs : Summable (fun p : Nat.Primes => weight σ p.val)) : 1 < σ := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have sub : Summable (fun p : Nat.Primes => (p.val : ℝ) ^ (-σ)) := by
    refine (hs.mul_left (Real.log 2)⁻¹).of_nonneg_of_le
      (fun p => Real.rpow_nonneg (Nat.cast_nonneg _) _) ?_
    intro p
    have hlog := Real.log_le_log (by norm_num : (0:ℝ) < 2)
      (show (2 : ℝ) ≤ p.val by exact_mod_cast p.prop.two_le)
    rw [weight, vonMangoldt_apply_prime p.prop, Real.rpow_neg (Nat.cast_nonneg _),
      div_eq_mul_inv, ← mul_assoc]
    exact le_mul_of_one_le_left (by positivity) ((one_le_inv_mul₀ hl).mpr hlog)
  linarith [Nat.Primes.summable_rpow.mp sub]

theorem weight_summable_iff (σ : ℝ) : Summable (weight σ) ↔ 1 < σ := by
  constructor
  · exact fun h => prime_test (h.comp_injective Subtype.val_injective)
  · intro h
    have hs := LSeriesSummable_vonMangoldt (s := (σ : ℂ)) (by simpa)
    unfold LSeriesSummable at hs
    refine hs.norm.congr fun n => ?_
    rw [LSeries.norm_term_eq, weight]
    by_cases hn : n = 0
    · simp [hn]
    · simp [hn, Complex.norm_real, Real.norm_of_nonneg vonMangoldt_nonneg]

/-- Only the prime entries are required. All other frequencies are free. -/
theorem fixed_pair_forces {σ : ℝ} (x y : State)
    (hx : ∀ p : Nat.Primes, ‖⟪x p.val, y p.val⟫_ℂ‖ = weight σ p.val) : 1 < σ := by
  refine prime_test ?_
  have h := (lp.summable_inner (𝕜 := ℂ) x y).norm
  exact (h.comp_injective (show Function.Injective (fun p : Nat.Primes => p.val)
    from Subtype.val_injective)).congr hx

def prepared (σ : ℝ) (h : 1 < σ) : State :=
  ⟨fun n => (Real.sqrt (weight σ n) : ℂ), by
    apply memℓp_gen
    simpa [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (weight_nonneg σ _)] using (weight_summable_iff σ).mpr h⟩

theorem prepared_mass (σ : ℝ) (h : 1 < σ) (n : ℕ) :
    ⟪prepared σ h n, prepared σ h n⟫_ℂ = (weight σ n : ℂ) := by
  rw [inner_self_eq_norm_sq_to_K]
  change ((‖(Real.sqrt (weight σ n) : ℂ)‖ : ℝ) : ℂ) ^ 2 = _
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), ← Complex.ofReal_pow,
    Real.sq_sqrt (weight_nonneg σ n)]

/-- Tests can ask for any finite collection, including singleton windows. -/
def Matches (σ : ℝ) (x y : State) : Prop :=
  ∀ S : Finset ℕ, ∑ n ∈ S, ⟪x n, y n⟫_ℂ = ∑ n ∈ S, (weight σ n : ℂ)

theorem represented_iff (σ : ℝ) : (∃ x y : State, Matches σ x y) ↔ 1 < σ := by
  constructor
  · rintro ⟨x, y, h⟩
    apply fixed_pair_forces x y
    intro p
    have eq : ⟪x p.val, y p.val⟫_ℂ = (weight σ p.val : ℂ) := by
      simpa using h {p.val}
    rw [eq, Complex.norm_real, Real.norm_of_nonneg (weight_nonneg σ p.val)]
  · intro h
    exact ⟨prepared σ h, prepared σ h, fun S =>
      Finset.sum_congr rfl (fun n _ => prepared_mass σ h n)⟩

/-- A filter exp(-τ log n) shifts the exponent by τ. Equality fails at τ = 1/2. -/
theorem damping_threshold (τ : ℝ) :
    (∃ x y : State, Matches (1/2 + τ) x y) ↔ 1/2 < τ := by
  rw [represented_iff]
  constructor <;> intro h <;> linarith

def rotation (t : ℝ) (n : ℕ) : ℂ :=
  Complex.exp ((-(t * Real.log n) : ℝ) * Complex.I)

theorem rotation_prime (t : ℝ) (p : Nat.Primes) :
    rotation t p.val = (p.val : ℂ) ^ (-(t : ℂ) * Complex.I) :=
  (prime_phase_factor p t).symm

theorem rotation_unit (t : ℝ) (n : ℕ) : ‖rotation t n‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

def evolve (t : ℝ) (x : State) : State :=
  ⟨fun n => rotation t n • x n, by
    apply memℓp_gen
    simpa only [norm_smul, rotation_unit, one_mul] using
      (lp.hasSum_norm (p := 2) (by norm_num) x).summable⟩

theorem evolve_zero (x : State) : evolve 0 x = x := by
  apply lp.ext
  funext n
  change rotation 0 n • x n = x n
  simp [rotation]

theorem evolve_add (s t : ℝ) (x : State) :
    evolve (s+t) x = evolve s (evolve t x) := by
  apply lp.ext
  funext n
  change rotation (s+t) n • x n = rotation s n • rotation t n • x n
  rw [smul_smul]
  unfold rotation
  rw [← Complex.exp_add]
  push_cast
  congr 2
  ring

theorem evolve_inverse (t : ℝ) (x : State) : evolve (-t) (evolve t x) = x := by
  rw [← evolve_add, neg_add_cancel, evolve_zero]

theorem evolve_isometry (t : ℝ) (x : State) : ‖evolve t x‖ = ‖x‖ := by
  have h : (fun n => ‖evolve t x n‖ ^ 2) = (fun n => ‖x n‖ ^ 2) := by
    funext n
    change ‖rotation t n • x n‖ ^ 2 = _
    rw [norm_smul, rotation_unit, one_mul]
  have h₁ : HasSum (fun n => ‖evolve t x n‖ ^ 2) (‖evolve t x‖ ^ 2) := by
    simpa using lp.hasSum_norm (p := 2) (by norm_num) (evolve t x)
  have h₂ : HasSum (fun n => ‖x n‖ ^ 2) (‖x‖ ^ 2) := by
    simpa using lp.hasSum_norm (p := 2) (by norm_num) x
  rw [h] at h₁
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (h₁.unique h₂)

theorem phase_divisor (t : ℝ) (n : ℕ) (hn : n ≠ 0) :
    rotation t n = ((n : ℂ) ^ ((t : ℂ) * Complex.I))⁻¹ := by
  have hp : 0 < (n : ℝ) := by positivity
  change _ = (((n : ℝ) : ℂ) ^ _)⁻¹
  rw [← Complex.cpow_neg,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hp.ne'),
    ← Complex.ofReal_log hp.le]
  unfold rotation
  push_cast
  congr 1
  ring

theorem evolved_entry (σ : ℝ) (h : 1 < σ) (t : ℝ) (n : ℕ) :
    ⟪prepared σ h n, evolve t (prepared σ h) n⟫_ℂ =
      LSeries.term (fun k => (Λ k : ℂ)) ((σ : ℂ) + t * Complex.I) n := by
  change ⟪prepared σ h n, rotation t n • prepared σ h n⟫_ℂ = _
  rw [inner_smul_right, prepared_mass]
  by_cases hn : n = 0
  · simp [hn, weight]
  · rw [phase_divisor t n hn, weight, LSeries.term_of_ne_zero hn, Complex.ofReal_div,
      Complex.ofReal_cpow (Nat.cast_nonneg _), Complex.ofReal_natCast,
      Complex.cpow_add _ _ (by exact_mod_cast hn : (n : ℂ) ≠ 0)]
    simp only [div_eq_mul_inv, mul_inv_rev]
    exact mul_left_comm _ _ _

/-- The preparation is fixed for all t. The convergence region is explicit. -/
theorem autocorrelation (σ : ℝ) (h : 1 < σ) (t : ℝ) :
    ⟪prepared σ h, evolve t (prepared σ h)⟫_ℂ =
      -deriv riemannZeta ((σ : ℂ) + t * Complex.I) /
        riemannZeta ((σ : ℂ) + t * Complex.I) := by
  rw [lp.inner_eq_tsum]
  refine Eq.trans (tsum_congr (evolved_entry σ h t)) ?_
  exact LSeries_vonMangoldt_eq_deriv_riemannZeta_div (by simpa)

open Filter

/-- Total positive weight through a cutoff, before normalization. -/
def mass (σ : ℝ) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.range N, weight σ n

theorem mass_escapes {σ : ℝ} (h : σ ≤ 1) :
    Tendsto (mass σ) atTop atTop := by
  exact (not_summable_iff_tendsto_nat_atTop_of_nonneg (weight_nonneg σ)).mp
    (mt (weight_summable_iff σ).mp (not_lt.mpr h))

/-- No fixed band carries a positive limiting share of the normalized preparation. -/
theorem normalized_band {σ : ℝ} (h : σ ≤ 1) (K : ℕ) :
    Tendsto (fun N => mass σ K / mass σ N) atTop (nhds 0) := by
  simpa only [div_eq_mul_inv, mul_zero, Pi.inv_apply] using
    (tendsto_const_nhds (x := mass σ K)).mul (mass_escapes h).inv_tendsto_atTop

def truncated (σ : ℝ) (N : ℕ) : State :=
  ⟨fun n => if n < N then (Real.sqrt (weight σ n) : ℂ) else 0, by
    apply memℓp_gen
    apply summable_of_ne_finset_zero (s := Finset.range N)
    intro n hn
    simp [show ¬ n < N by simpa using hn]⟩

theorem truncated_entry (σ : ℝ) (N n : ℕ) :
    ⟪truncated σ N n, truncated σ N n⟫_ℂ =
      if n < N then (weight σ n : ℂ) else 0 := by
  rw [inner_self_eq_norm_sq_to_K]
  change ((‖if n < N then (Real.sqrt (weight σ n) : ℂ) else 0‖ : ℝ) : ℂ) ^ 2 = _
  split
  · rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), ← Complex.ofReal_pow,
      Real.sq_sqrt (weight_nonneg σ n)]
  · simp

theorem truncated_signal (σ : ℝ) (N : ℕ) (t : ℝ) :
    ⟪truncated σ N, evolve t (truncated σ N)⟫_ℂ =
      ∑ n ∈ Finset.range N, rotation t n * (weight σ n : ℂ) := by
  rw [lp.inner_eq_tsum]
  refine (tsum_eq_sum (s := Finset.range N) ?_).trans ?_
  · intro n hn
    change ⟪truncated σ N n, rotation t n • truncated σ N n⟫_ℂ = _
    rw [inner_smul_right, truncated_entry, ite_eq_right (mt Finset.mem_range.mpr hn), mul_zero]
  · refine Finset.sum_congr rfl fun n hn => ?_
    change ⟪truncated σ N n, rotation t n • truncated σ N n⟫_ℂ = _
    rw [inner_smul_right, truncated_entry, ite_eq_left (Finset.mem_range.mp hn)]

theorem truncated_norm (σ : ℝ) (N : ℕ) : ‖truncated σ N‖ ^ 2 = mass σ N := by
  have h := truncated_signal σ N 0
  rw [evolve_zero, inner_self_eq_norm_sq_to_K] at h
  apply Complex.ofReal_injective
  simpa [rotation, mass] using h

/-- At σ = 1/2 the finite signal has the positive-length prime-power terms
of the modulated explicit formula, before the window and overall sign. -/
theorem critical_term (t : ℝ) (p : Nat.Primes) (m : ℕ+) :
    rotation t (p.val ^ (m : ℕ)) * (weight (1/2) (p.val ^ (m : ℕ)) : ℂ) =
      ((modeEnergy p / (p.val : ℝ) ^ (((m : ℕ) : ℝ) / 2) : ℝ) : ℂ) *
        ((p.val : ℂ) ^ (-(t : ℂ) * Complex.I)) ^ (m : ℕ) := by
  rw [at_power, mul_one_div, mul_comm, prime_phase_factor, ← Complex.exp_nat_mul]
  unfold rotation modeEnergy
  rw [Nat.cast_pow, Real.log_pow]
  push_cast
  congr 2
  ring

/-- Divergence concerns the cutoff, with no elapsed time in the limit. -/
theorem critical_preparation :
    Tendsto (fun N => ‖truncated (1/2) N‖ ^ 2) atTop atTop := by
  simp_rw [truncated_norm]
  exact mass_escapes (by norm_num)

/-- A necessary bound even when both states may depend on the cutoff.
Matching just the zero-parameter signal within absolute error ε suffices. -/
theorem pair_bound (σ : ℝ) (N : ℕ) (x y : State) (ε : ℝ)
    (h : ‖(mass σ N : ℂ) - ⟪x, y⟫_ℂ‖ ≤ ε) :
    mass σ N - ε ≤ ‖x‖ * ‖y‖ := by
  have hn : 0 ≤ mass σ N := Finset.sum_nonneg fun n _ => weight_nonneg σ n
  have he := norm_sub_norm_le (mass σ N : ℂ) ⟪x, y⟫_ℂ
  rw [Complex.norm_real, Real.norm_of_nonneg hn] at he
  exact le_trans (sub_le_comm.mp (he.trans h)) (norm_inner_le_norm _ _)

/-- The finite preparation meets the exact bound with equality. -/
theorem optimal_pair (σ : ℝ) (N : ℕ) :
    ⟪truncated σ N, truncated σ N⟫_ℂ = (mass σ N : ℂ) ∧
    ‖truncated σ N‖ * ‖truncated σ N‖ = mass σ N := by
  constructor
  · have h := truncated_signal σ N 0
    rw [evolve_zero] at h
    simpa [rotation, mass] using h
  · rw [← sq, truncated_norm]

theorem pair_product_escapes {σ : ℝ} (hσ : σ ≤ 1) (x y : ℕ → State) (ε : ℝ)
    (h : ∀ N, ‖(mass σ N : ℂ) - ⟪x N, y N⟫_ℂ‖ ≤ ε) :
    Tendsto (fun N => ‖x N‖ * ‖y N‖) atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [(mass_escapes hσ).eventually (eventually_ge_atTop (b + ε))] with N hN
  exact (le_sub_iff_add_le.mpr hN).trans (pair_bound σ N (x N) (y N) ε (h N))

end Unification.PrimeOrbitStates

#print axioms Unification.PrimeOrbitStates.weight_nonneg
#print axioms Unification.PrimeOrbitStates.at_power
#print axioms Unification.PrimeOrbitStates.prime_test
#print axioms Unification.PrimeOrbitStates.weight_summable_iff
#print axioms Unification.PrimeOrbitStates.fixed_pair_forces
#print axioms Unification.PrimeOrbitStates.prepared_mass
#print axioms Unification.PrimeOrbitStates.represented_iff
#print axioms Unification.PrimeOrbitStates.damping_threshold
#print axioms Unification.PrimeOrbitStates.rotation_prime
#print axioms Unification.PrimeOrbitStates.rotation_unit
#print axioms Unification.PrimeOrbitStates.evolve_zero
#print axioms Unification.PrimeOrbitStates.evolve_add
#print axioms Unification.PrimeOrbitStates.evolve_inverse
#print axioms Unification.PrimeOrbitStates.evolve_isometry
#print axioms Unification.PrimeOrbitStates.phase_divisor
#print axioms Unification.PrimeOrbitStates.evolved_entry
#print axioms Unification.PrimeOrbitStates.autocorrelation
#print axioms Unification.PrimeOrbitStates.mass_escapes
#print axioms Unification.PrimeOrbitStates.normalized_band
#print axioms Unification.PrimeOrbitStates.truncated_entry
#print axioms Unification.PrimeOrbitStates.truncated_signal
#print axioms Unification.PrimeOrbitStates.truncated_norm
#print axioms Unification.PrimeOrbitStates.critical_term
#print axioms Unification.PrimeOrbitStates.critical_preparation
#print axioms Unification.PrimeOrbitStates.pair_bound
#print axioms Unification.PrimeOrbitStates.optimal_pair
#print axioms Unification.PrimeOrbitStates.pair_product_escapes
