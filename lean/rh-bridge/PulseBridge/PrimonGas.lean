import Mathlib.NumberTheory.EulerProduct.DirichletLSeries

/-! The partition identities from `Unification.PrimonGas`, using pinned Mathlib's
factorization equivalence and the same `riemannZeta` as `RiemannZetaZerosOnLine`. -/

namespace PulseBridge.PrimonGas

open Filter
open scoped BigOperators Topology

/-- A state assigns a natural-number occupation to each prime, with finite support. -/
abbrev OccupationState := Nat.Primes →₀ ℕ

private def factorizationSupportEquiv :
    ℕ+ ≃ {f : ℕ →₀ ℕ // ↑f.support ⊆ {p : ℕ | p.Prime}} :=
  Nat.factorizationEquiv.trans (Equiv.subtypeEquivRight fun _ =>
    ⟨fun h _ hp => h _ hp, fun h _ hp => h hp⟩)

/-- Unique factorization identifies positive integers with the occupation states. -/
noncomputable def occupationEquiv : ℕ+ ≃ OccupationState :=
  factorizationSupportEquiv.trans (Finsupp.restrictSupportEquiv {p : ℕ | p.Prime} ℕ)

/-- Reconstruct the positive integer encoded by a state. -/
noncomputable def ofPrimeFinsupp : OccupationState → ℕ+ :=
  occupationEquiv.symm

/-- Each quantum in mode `p` contributes energy `log p`. -/
noncomputable def energy (a : OccupationState) : ℝ :=
  a.sum fun p e => (e : ℝ) * Real.log (p.val : ℝ)

theorem energy_eq_log (a : OccupationState) :
    energy a = Real.log (ofPrimeFinsupp a : ℝ) := by
  change ({p : ℕ | p.Prime} →₀ ℕ) at a
  let f := (Finsupp.restrictSupportEquiv {p : ℕ | p.Prime} ℕ).symm a
  change energy a = Real.log (factorizationSupportEquiv.symm f : ℝ)
  rw [Real.log_nat_eq_sum_factorization]
  change energy a = (factorizationSupportEquiv (factorizationSupportEquiv.symm f)).val.sum _
  rw [Equiv.apply_symm_apply]
  dsimp only [f]
  rw [Finsupp.restrictSupportEquiv_symm_apply_coe, Finsupp.extendDomain_eq_embDomain_subtype,
    Finsupp.sum_embDomain]
  rfl

/-- The sum of Boltzmann weights of the occupation states. -/
noncomputable def partition (β : ℝ) : ℝ :=
  ∑' a : OccupationState, Real.exp (-β * energy a)

theorem partition_eq_tsum_rpow (β : ℝ) :
    partition β = ∑' n : ℕ+, (n : ℝ) ^ (-β) := by
  unfold partition
  rw [← occupationEquiv.tsum_eq]
  apply tsum_congr
  intro n
  rw [energy_eq_log]
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr n.pos
  simp only [ofPrimeFinsupp, Equiv.symm_apply_apply, Real.rpow_def_of_pos hn, mul_comm]

/-- The positive-integer Dirichlet series equals Mathlib's zeta on the real axis above one. -/
theorem tsum_rpow_eq_zeta {β : ℝ} (hβ : 1 < β) :
    Complex.ofReal (∑' n : ℕ+, (n : ℝ) ^ (-β)) = riemannZeta (β : ℂ) := by
  have hs : 1 < (β : ℂ).re := by simpa using hβ
  rw [tsum_pnat_eq_tsum_succ (f := fun n : ℕ => (n : ℝ) ^ (-β)),
    Complex.ofReal_tsum, zeta_eq_tsum_one_div_nat_add_one_cpow hs]
  apply tsum_congr
  intro n
  rw [Real.rpow_neg (Nat.cast_nonneg _), Complex.ofReal_inv,
    Complex.ofReal_cpow (Nat.cast_nonneg _), Complex.ofReal_natCast, Nat.cast_succ, one_div]

theorem partition_eq_zeta {β : ℝ} (hβ : 1 < β) :
    (partition β : ℂ) = riemannZeta (β : ℂ) := by
  rw [partition_eq_tsum_rpow]
  exact tsum_rpow_eq_zeta hβ

/-- Finite partial Euler products converge to the occupation partition sum. -/
theorem partition_hasProd {β : ℝ} (hβ : 1 < β) :
    HasProd (fun p : Nat.Primes => (1 - (p.val : ℝ) ^ (-β))⁻¹) (partition β) := by
  have hs : 1 < (β : ℂ).re := by simpa using hβ
  have hre : Tendsto (fun s : Finset Nat.Primes =>
      (∏ p ∈ s, (1 - (p : ℂ) ^ (-(β : ℂ)))⁻¹).re)
      atTop (𝓝 (riemannZeta (β : ℂ)).re) :=
    (Complex.continuous_re.tendsto _).comp (riemannZeta_eulerProduct_hasProd hs)
  have hfactor (p : Nat.Primes) :
      (1 - (p : ℂ) ^ (-(β : ℂ)))⁻¹ = (((1 - (p.val : ℝ) ^ (-β))⁻¹ : ℝ) : ℂ) := by
    rw [Complex.ofReal_inv, Complex.ofReal_sub, Complex.ofReal_one,
      Complex.ofReal_cpow (Nat.cast_nonneg p.val), Complex.ofReal_natCast, Complex.ofReal_neg]
  simp_rw [hfactor, ← Complex.ofReal_prod, Complex.ofReal_re] at hre
  rw [← partition_eq_zeta hβ, Complex.ofReal_re] at hre
  exact hre

theorem partition_eq_euler {β : ℝ} (hβ : 1 < β) :
    partition β = ∏' p : Nat.Primes, (1 - (p.val : ℝ) ^ (-β))⁻¹ :=
  (partition_hasProd hβ).tprod_eq.symm

end PulseBridge.PrimonGas
