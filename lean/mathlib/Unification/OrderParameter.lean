import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# The Kuramoto order parameter

Reading. The order parameter measures how much of the population keeps one shared clock.
At `r = 1` the phases give one shared clock record. At `r = 0` the aggregate gives no
shared phase record.
-/

namespace Unification.OrderParameter

open scoped BigOperators

/-- The modulus of the mean of the unit complex phase factors. -/
noncomputable def orderParameter {N : ℕ} (θ : Fin N → ℝ) : ℝ :=
  ‖(∑ j, Complex.exp (Complex.I * (θ j : ℂ))) / (N : ℂ)‖

private theorem orderParameter_eq_norm_sum_div {N : ℕ} (θ : Fin N → ℝ) :
    orderParameter θ = ‖∑ j, Complex.exp (Complex.I * (θ j : ℂ))‖ / (N : ℝ) := by
  rw [orderParameter, Complex.norm_div, Complex.norm_natCast]

/-- The mean of the phase factors has modulus at most one. -/
theorem order_le_one {N : ℕ} (hN : 0 < N) (θ : Fin N → ℝ) : orderParameter θ ≤ 1 := by
  rw [orderParameter_eq_norm_sum_div, div_le_iff₀ (Nat.cast_pos.mpr hN), one_mul]
  simpa only [Complex.norm_exp_I_mul_ofReal, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one] using
    norm_sum_le Finset.univ (fun j => Complex.exp (Complex.I * (θ j : ℂ)))

/-- The modulus is one exactly when all phases coincide modulo `2π`. -/
theorem order_eq_one_iff {N : ℕ} (hN : 0 < N) (θ : Fin N → ℝ) :
    orderParameter θ = 1 ↔
      ∀ i j, Complex.exp (Complex.I * (θ i : ℂ)) = Complex.exp (Complex.I * (θ j : ℂ)) := by
  let z : Fin N → ℂ := fun j => Complex.exp (Complex.I * (θ j : ℂ))
  have hnorm (j : Fin N) : ‖z j‖ = 1 := Complex.norm_exp_I_mul_ofReal (θ j)
  have hsum_norms : (∑ j, ‖z j‖) = (N : ℝ) := by simp [hnorm]
  rw [orderParameter_eq_norm_sum_div, div_eq_iff (Nat.cast_ne_zero.mpr hN.ne'), one_mul]
  change ‖∑ j, z j‖ = (N : ℝ) ↔ ∀ i j, z i = z j
  constructor
  · intro h i j
    by_cases hij : i = j
    · exact congrArg z hij
    -- Equality for the full sum forces equality for each pair of summands.
    let pair : Finset (Fin N) := {i, j}
    have hsplit : z i + z j + ∑ k ∈ pairᶜ, z k = ∑ k, z k := by
      simpa [pair, Finset.sum_pair hij] using Finset.sum_add_sum_compl pair z
    have hsplit_norms : ‖z i‖ + ‖z j‖ + ∑ k ∈ pairᶜ, ‖z k‖ = (N : ℝ) := by
      simpa [pair, Finset.sum_pair hij, hsum_norms] using
        Finset.sum_add_sum_compl pair (fun k => ‖z k‖)
    have hpair : ‖z i + z j‖ = ‖z i‖ + ‖z j‖ := by
      apply le_antisymm (norm_add_le _ _)
      have hbound := (norm_add_le (z i + z j) (∑ k ∈ pairᶜ, z k)).trans
        (add_le_add le_rfl (norm_sum_le pairᶜ z))
      rw [hsplit, h] at hbound
      linarith only [hbound, hsplit_norms]
    simpa only [hnorm, one_smul] using (norm_add_eq_iff_real.mp hpair)
  · intro h
    let j₀ : Fin N := ⟨0, hN⟩
    have hsum : (∑ j, z j) = (N : ℂ) * z j₀ := by
      simp_rw [fun j => h j j₀]
      simp [nsmul_eq_mul]
    rw [hsum, Complex.norm_mul, Complex.norm_natCast, hnorm, mul_one]

/-- Equally spaced phases around the circle give vanishing order for `N ≥ 2`. -/
theorem order_zero_splay {N : ℕ} (hN : 2 ≤ N) :
    orderParameter (fun j : Fin N => 2 * Real.pi * (j.val : ℝ) / (N : ℝ)) = 0 := by
  let ζ := Complex.exp (2 * Real.pi * Complex.I / (N : ℂ))
  have hζ : IsPrimitiveRoot ζ N := Complex.isPrimitiveRoot_exp N (by omega)
  have hphase (j : Fin N) :
      Complex.exp (Complex.I * ((2 * Real.pi * (j.val : ℝ) / (N : ℝ) : ℝ) : ℂ)) =
        ζ ^ j.val := by
    change _ = Complex.exp (2 * Real.pi * Complex.I / (N : ℂ)) ^ j.val
    rw [← Complex.exp_nat_mul]
    push_cast
    congr 1
    ring
  simp only [orderParameter, hphase, Fin.sum_univ_eq_sum_range,
    hζ.geom_sum_eq_zero (show 1 < N from hN), zero_div, norm_zero]

/-- Adding a common phase rotates the mean and preserves its modulus. -/
theorem order_invariant_shift {N : ℕ} (θ : Fin N → ℝ) (c : ℝ) :
    orderParameter (fun j => θ j + c) = orderParameter θ := by
  simp only [orderParameter_eq_norm_sum_div, Complex.ofReal_add, mul_add, Complex.exp_add,
    ← Finset.sum_mul, Complex.norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one]

#print axioms order_le_one
#print axioms order_eq_one_iff
#print axioms order_zero_splay
#print axioms order_invariant_shift

end Unification.OrderParameter
