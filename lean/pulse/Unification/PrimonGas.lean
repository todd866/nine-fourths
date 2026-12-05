import Unification.Primes

/-!
# The primon gas

A bosonic state assigns finitely supported occupations to the prime modes, each with energy
`log p` per quantum. Its time phase factors into one phase per occupied mode. The partition
sum converges precisely for `β > 1`, where it gives the Riemann zeta function and its Euler
product. The sum diverges as `β` approaches `1` from above.

## Reading

This Hilbert–Pólya reading starts from one infinite-dimensional universe. In the gas
description, its state-defined time flow ticks in prime beats. The Bost–Connes dynamics and
the thermal-time hypothesis motivate the modular-flow reading of these phases. At `β = 1`
the gas description stops. The nontrivial zeros lie past that boundary in the critical strip,
where the gas cannot describe the whole. In this reading the whole condenses and must form
the record of time.
“All zero-waves at the self-dual line” is the corresponding reading of the Riemann
Hypothesis. Its proof belongs to the separate RH spine.

## Sources

* B. Julia, [*Statistical theory of numbers*](https://doi.org/10.1007/978-3-642-75405-0_30),
  in *Number Theory and Physics* (1990), 276–293.
* D. Spector, [*Supersymmetry and the Moebius inversion function*](https://doi.org/10.1007/BF02096755),
  Commun. Math. Phys. **127** (1990), 239–252.
* J.-B. Bost and A. Connes, [*Hecke algebras, type III factors and phase transitions with
  spontaneous symmetry breaking in number theory*](https://doi.org/10.1007/BF01589495),
  Selecta Math. **1** (1995), 411–457.
* A. Connes and C. Rovelli, [*Von Neumann algebra automorphisms and time-thermodynamics
  relation in generally covariant quantum theories*](https://arxiv.org/abs/gr-qc/9406019),
  Class. Quantum Grav. **11** (1994), 2899–2917 (thermal time).
* A. Connes, [*Trace formula in noncommutative geometry and the zeros of the Riemann zeta
  function*](https://arxiv.org/abs/math/9811068), Selecta Math. **5** (1999), 29–106
  (critical zeros as an absorption spectrum).
-/

namespace Unification.PrimonGas

open Filter Unification.Primes
open scoped BigOperators ComplexConjugate Topology

/-- Bosonic occupations with finite support in the type of primes. -/
abbrev OccupationState := PrimeSpace

/-- The sum of the occupied prime-mode energies `∑ₚ aₚ log p`. -/
noncomputable abbrev energy : OccupationState → ℝ := gasEnergy

/-- The total energy is the logarithm of the integer encoded by the occupation state. -/
theorem energy_eq_log (a : OccupationState) :
    energy a = Real.log (ofPrimeFinsupp a : ℝ) := by
  simpa only [primeFactorization_ofPrimeFinsupp] using
    gasEnergy_factorization (ofPrimeFinsupp a)

/-- The partition sum over occupation vectors at inverse temperature `β`.
Its convergence domain is given by `summable_occupation_weights_iff`. -/
noncomputable def partition (β : ℝ) : ℝ :=
  ∑' a : OccupationState, Real.exp (-β * energy a)

private noncomputable def occupationEquiv : ℕ+ ≃ OccupationState :=
  Equiv.ofBijective primeFactorization primeFactorization_bijective

private theorem partition_eq_gasPartition : partition = gasPartition := by
  funext β
  exact (occupationEquiv.tsum_eq (fun a => Real.exp (-β * energy a))).symm

/-- The occupation weights are summable precisely above inverse temperature `1`. -/
theorem summable_occupation_weights_iff (β : ℝ) :
    Summable (fun a : OccupationState => Real.exp (-β * energy a)) ↔ 1 < β := by
  rw [← occupationEquiv.summable_iff]
  change Summable (boltzmannWeight β) ↔ 1 < β
  have hweight : boltzmannWeight β = fun n : ℕ+ => ((n : ℝ) ^ β)⁻¹ := by
    funext n
    rw [boltzmannWeight_eq_one_div_rpow, one_div]
  rw [hweight, ← Equiv.pnatEquivNat.symm.summable_iff]
  change Summable (fun n : ℕ => (((n + 1 : ℕ) : ℝ) ^ β)⁻¹) ↔ 1 < β
  exact (summable_nat_add_iff 1).trans Real.summable_nat_rpow_inv

/-- In the convergence region the occupation partition sum equals `ζ(β)`. -/
theorem partition_eq_zeta {β : ℝ} (hβ : 1 < β) :
    (partition β : ℂ) = riemannZeta (β : ℂ) := by
  rw [partition_eq_gasPartition]
  exact ofReal_gasPartition_eq_riemannZeta hβ

/-- Each prime contributes the partition function `(1 - p^(-β))⁻¹` of one bosonic mode. -/
theorem partition_eq_euler {β : ℝ} (hβ : 1 < β) :
    partition β = ∏' p : Nat.Primes, (1 - (p.val : ℝ) ^ (-β))⁻¹ := by
  rw [partition_eq_gasPartition]
  exact gasPartition_eq_eulerProduct hβ

/-- The time phase `n^(it)` of the integer encoded by an occupation state. -/
noncomputable def timeFlow (t : ℝ) (a : OccupationState) : ℂ :=
  ((ofPrimeFinsupp a : ℕ) : ℂ) ^ (Complex.I * (t : ℂ))

private theorem natCast_cpow_eq_exp (n : ℕ) (hn : 0 < n) (z : ℂ) :
    (n : ℂ) ^ z = Complex.exp (z * (Real.log (n : ℝ) : ℂ)) := by
  rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn.ne'),
    Complex.ofReal_log (Nat.cast_nonneg n), Complex.ofReal_natCast, mul_comm]

/-- The time phase is the exponential of `it` times the state's energy. -/
theorem time_flow_eq_exp (t : ℝ) (a : OccupationState) :
    timeFlow t a = Complex.exp (Complex.I * (t : ℂ) * (energy a : ℂ)) := by
  rw [timeFlow, natCast_cpow_eq_exp _ (ofPrimeFinsupp a).pos, energy_eq_log]

/-- The phase of the reconstructed integer is the product of the occupied prime clocks. -/
theorem time_flow_factorises (t : ℝ) (a : OccupationState) :
    timeFlow t a = ∏ p ∈ a.support, (p.val : ℂ) ^ (Complex.I * (t : ℂ) * (a p : ℂ)) := by
  simp only [time_flow_eq_exp, energy, gasEnergy, Finsupp.sum, Complex.ofReal_sum,
    Finset.mul_sum, Complex.exp_sum]
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [natCast_cpow_eq_exp p.val p.prop.pos, modeEnergy]
  simp only [Complex.ofReal_mul, Complex.ofReal_natCast, mul_assoc]

/-- The occupation partition sum diverges to `+∞` as `β` approaches `1` from above. -/
theorem condensation_point : Tendsto partition (𝓝[>] 1) atTop := by
  simpa only [partition_eq_gasPartition] using gasPartition_tendsto_atTop

/-- The functional-equation involution `s ↦ 1 - s` preserves the real part exactly on the
self-dual line. -/
theorem functional_symmetric_point (s : ℂ) : (1 - s).re = s.re ↔ s.re = 1 / 2 := by
  simp only [Complex.sub_re, Complex.one_re]
  constructor <;> intro h <;> linarith

/-- Composing the functional-equation involution with conjugation fixes the self-dual
line pointwise. -/
theorem functional_reflection_fixed_iff (s : ℂ) : 1 - conj s = s ↔ s.re = 1 / 2 := by
  rw [Complex.ext_iff]
  simpa using functional_symmetric_point s

end Unification.PrimonGas

#print axioms Unification.PrimonGas.energy_eq_log
#print axioms Unification.PrimonGas.summable_occupation_weights_iff
#print axioms Unification.PrimonGas.partition_eq_zeta
#print axioms Unification.PrimonGas.partition_eq_euler
#print axioms Unification.PrimonGas.time_flow_eq_exp
#print axioms Unification.PrimonGas.time_flow_factorises
#print axioms Unification.PrimonGas.condensation_point
#print axioms Unification.PrimonGas.functional_symmetric_point
#print axioms Unification.PrimonGas.functional_reflection_fixed_iff
