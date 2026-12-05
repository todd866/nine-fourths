import Unification.ShearMultiplicity
import Unification.PrimeRecordResolution

/-! # Prime-power weights from the shear spectrum

For a finite Dirichlet series with first coefficient one, matching coefficients
in (-D') = D B determines the coefficients of B recursively over divisors.
Apply that recursion to the measured positive shear multiplicities.
-/

namespace Unification.ShearPrimeRecord

open ShearSpectralZeta
open scoped BigOperators

/-- Coefficients of the formal negative logarithmic derivative for a nonempty band.
The input consists of the normalized shear multiplicities at positive wavenumbers. -/
noncomputable def logSlope (K n : ℕ) : ℝ :=
  (normalizedShearMultiplicity K n : ℝ) * Real.log n -
    ∑ d ∈ n.properDivisors.attach, logSlope K d.val *
      (normalizedShearMultiplicity K (n / d.val) : ℝ)
termination_by n
decreasing_by exact (Nat.mem_properDivisors.mp d.property).2

/-- Through the largest resolved shear wavenumber the recovered weights are exactly Λ. -/
theorem logSlope_eq_vonMangoldt (K n : ℕ) (hn : 0 < n) (hK : n ≤ K) :
    logSlope K n = ArithmeticFunction.vonMangoldt n := by
  induction n using Nat.strong_induction_on
  rename_i n ih
  have unitWeight {m : ℕ} (hm : 0 < m) (hKm : m ≤ K) :
      (normalizedShearMultiplicity K m : ℝ) = 1 := by
    simp [normalizedShearMultiplicity_eq, hm.ne', hKm]
  rw [logSlope, unitWeight hn hK, one_mul]
  have hsum : (∑ d ∈ n.properDivisors.attach, logSlope K d.val *
      (normalizedShearMultiplicity K (n / d.val) : ℝ)) =
      ∑ d ∈ n.properDivisors, ArithmeticFunction.vonMangoldt d := by
    rw [← Finset.sum_attach n.properDivisors]
    apply Finset.sum_congr rfl
    intro d _
    have hlt := (Nat.mem_properDivisors.mp d.property).2
    have hd := Nat.pos_of_mem_properDivisors d.property
    have hdiv := Nat.one_lt_div_of_mem_properDivisors d.property
    rw [ih d.val hlt hd (hlt.le.trans hK), unitWeight hdiv.le ((Nat.div_le_self _ _).trans hK),
      mul_one]
  have hlog := ArithmeticFunction.vonMangoldt_sum (n := n)
  rw [← Nat.cons_self_properDivisors hn.ne', Finset.sum_cons] at hlog
  rw [hsum, ← hlog]
  abel

/-- Cumulative spectral weights up to a real cutoff. -/
noncomputable def record (K : ℕ) (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, logSlope K n

theorem record_eq_psi (K : ℕ) (x : ℝ) (h : ⌊x⌋₊ ≤ K) :
    record K x = Chebyshev.psi x := by
  apply Finset.sum_congr rfl
  intro n hn
  exact logSlope_eq_vonMangoldt K n (Finset.mem_Ioc.mp hn).1 ((Finset.mem_Ioc.mp hn).2.trans h)

/-- The previously specified Schoenfeld envelope applies to the observable in its band. -/
theorem relative_error_lt_of_scale (hS : PrimeRecordResolution.SchoenfeldBound)
    {K : ℕ} {x δ : ℝ} (hband : ⌊x⌋₊ ≤ K) (hx : 73.2 ≤ x) (hδ : 0 < δ)
    (hscale : Real.log x ^ 4 / (8 * Real.pi * δ) ^ 2 ≤ x) :
    |(record K x - x) / x| < δ := by
  rw [record_eq_psi K x hband]
  exact PrimeRecordResolution.relative_error_lt_of_scale hS hx hδ hscale

end Unification.ShearPrimeRecord

#print axioms Unification.ShearPrimeRecord.logSlope_eq_vonMangoldt
#print axioms Unification.ShearPrimeRecord.record_eq_psi
#print axioms Unification.ShearPrimeRecord.relative_error_lt_of_scale
