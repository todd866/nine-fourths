import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeriesComplex
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.NumberTheory.LSeries.RiemannZeta

/-!
# Smooth-cut residues and the Riemann zeta value

Summing infinitely many modes through any smooth cut leaves a cut-dependent part plus a
cut-independent residue. The residue is the whole's signature; the cut part is the registrar's
accounting.

**THESIS.** That signature is the analytic continuation value `ζ(s)`: regulators may reshuffle
finite layers, but the residue term they leave behind is the same zeta number in every smooth
class.

The regulators themselves are not proved here from first principles when Mathlib stops short;
they are named hypothesis structures, never global postulates.
-/

namespace Unification.ZetaResidue

open scoped BigOperators Topology
open MeasureTheory Filter Complex Real Set

/-! ## Cut weights in the convergent half-plane -/

/-- A mode amplitude `j ^ (-s)` with cutoff weight `φ N j` on positive indices `j = n + 1`. -/
noncomputable def weightedMode (s : ℂ) (φ : ℕ → ℕ → ℂ) (N n : ℕ) : ℂ :=
  φ N n / (n + 1 : ℂ) ^ s

/-- For `Re s > 1` and cutoff weights `φ N j → 1` with `|φ N j| ≤ 1`, the weighted mode sum
converges to `ζ(s)` (dominated convergence): the cut does not matter in the absolutely convergent regime. -/
theorem residue_convergent {s : ℂ} (hs : 1 < s.re) {φ : ℕ → ℕ → ℂ}
    (hφ_bound : ∀ N n, ‖φ N n‖ ≤ 1)
    (hφ_lim : ∀ n, Tendsto (fun N => φ N n) atTop (𝓝 1)) :
    Tendsto (fun N => ∑' n, weightedMode s φ N n) atTop (𝓝 (riemannZeta s)) := by
  let g := fun n : ℕ => (1 : ℂ) / (n + 1 : ℂ) ^ s
  let bound : ℕ → ℝ := fun n => 1 / (n + 1 : ℝ) ^ s.re
  have h_sum : Summable bound := by
    have h := (summable_nat_add_iff (f := fun m : ℕ => (1 : ℝ) / (m : ℝ) ^ s.re) 1).mpr
      (Real.summable_one_div_nat_rpow.mpr hs)
    convert h with n <;> simp [bound, Nat.cast_add, Nat.cast_one]
  have hab : ∀ n, Tendsto (fun N => weightedMode s φ N n) atTop (𝓝 (g n)) := by
    intro n
    simpa [weightedMode, g, one_div, div_eq_mul_inv] using (hφ_lim n).mul tendsto_const_nhds
  have h_bound : ∀ N n, ‖weightedMode s φ N n‖ ≤ bound n := by
    intro N n
    dsimp only [weightedMode, bound]
    rw [norm_div]
    gcongr
    · exact hφ_bound N n
    · rw [← Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_add_one_pos n)]
      simp [Nat.cast_add, Nat.cast_one]
  have h_dom : ∀ᶠ N in atTop, ∀ n, ‖weightedMode s φ N n‖ ≤ bound n :=
    eventually_atTop.mpr ⟨0, fun N _ n => h_bound N n⟩
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]
  exact tendsto_tsum_of_dominated_convergence h_sum hab h_dom

/-! ## Stefan–Boltzmann spectral integral -/

/-- **NAMED PREMISE:** The Bose–Einstein weight integral linking black-body spectral density to
`ζ(4)`. Mathlib does not yet supply this identity at this dependency pin; it is entered as a
structure field rather than a global postulate. -/
structure StefanBoltzmannBoseIntegral where
  integral_eq_gamma_zeta :
    ∫ x in Ioi (0 : ℝ), x ^ 3 / (Real.exp x - 1) =
      Real.Gamma 4 * (riemannZeta 4).re

theorem riemannZeta_four_real : (riemannZeta 4).re = Real.pi ^ 4 / 90 := by
  rw [riemannZeta_four]
  norm_cast

/-- `Γ(4) ζ(4) = π⁴/15` from Mathlib's values at `4`. -/
theorem gamma_four_mul_zeta_four : Real.Gamma 4 * (riemannZeta 4).re = Real.pi ^ 4 / 15 := by
  have hg : Real.Gamma 4 = Nat.factorial 3 := by simpa using Real.Gamma_nat_eq_factorial 3
  rw [hg, riemannZeta_four_real, Nat.factorial]
  field_simp
  ring

/-- **CONDITIONAL** on `StefanBoltzmannBoseIntegral`: the Bose integral equals `π⁴/15`. -/
theorem stefan_boltzmann_zeta (H : StefanBoltzmannBoseIntegral) :
    ∫ x in Ioi (0 : ℝ), x ^ 3 / (Real.exp x - 1) = Real.pi ^ 4 / 15 := by
  rw [H.integral_eq_gamma_zeta, gamma_four_mul_zeta_four]

/-! ## Casimir cubic regularisation -/

theorem riemannZeta_neg_three : riemannZeta (-3) = 1 / 120 := by
  have h := riemannZeta_neg_nat_eq_bernoulli 3
  rw [show bernoulli 4 = -1 / 30 from by decide +kernel] at h
  norm_num at h
  exact h

/-- **NAMED PREMISE:** The step `regularised Σ n³ = ζ(−3)` is assumed here; the arithmetic from
that identification to the pressure coefficient is proved below. -/
structure CasimirCubicRegularisation where
  regularised_cubic : ℂ
  regularised_cubic_eq_zeta_neg_three : regularised_cubic = riemannZeta (-3)

/-- From `ζ(−3) = 1/120`, the standard Casimir pressure ratio `π²/240`. -/
theorem casimir_coefficient :
    Real.pi ^ 2 / 240 = Real.pi ^ 2 * (riemannZeta (-3)).re / 2 := by
  rw [riemannZeta_neg_three,
    show ((1 : ℂ) / 120).re = (1 : ℝ) / 120 by simp [Complex.div_re, Complex.one_re]]
  ring

/-- **CONDITIONAL** on `CasimirCubicRegularisation` (premise `regularised_cubic = ζ(−3)`). -/
theorem casimir_coefficient_from_regularisation (R : CasimirCubicRegularisation) :
    Real.pi ^ 2 / 240 = Real.pi ^ 2 * R.regularised_cubic.re / 2 := by
  rw [casimir_coefficient, R.regularised_cubic_eq_zeta_neg_three]

/-! ## Smooth-cut Mellin residue premise -/

/-- Weighted tail `∑_j φ(j/N) j^{-s}` with `j` running over positive integers. -/
noncomputable def cutoffWeightedTSum (φ : ℝ → ℝ) (N : ℕ) (s : ℂ) : ℂ :=
  ∑' n : ℕ, ((φ ((n + 1) / N) : ℂ) / (n + 1 : ℂ) ^ s)

/-- **NAMED PREMISE:** Smooth cutoff Mellin/Euler–Maclaurin asymptotic
`∑ φ(j/N) j^{-s} = N^{1-s} φ̃(1-s) + ζ(s) + o(1)` for compactly supported smooth `φ` with
`φ(0) = 1`. Full analytic proofs are not available in Mathlib at this pin; consequences for the
residue and for imaginary arguments are derived from the named fields. -/
structure CutIndependentResiduePremise (φ : ℝ → ℝ) (φ_tilde : ℂ → ℂ) where
  φ_zero : φ 0 = 1
  /-- Cut-registrar part plus residue: limit of the regularised partial sum. -/
  asymptotic :
    ∀ {s : ℂ}, 1 < s.re →
      Tendsto (fun N =>
            cutoffWeightedTSum φ N s - (N : ℂ) ^ (1 - s) * φ_tilde (1 - s))
          atTop (𝓝 (riemannZeta s))
  /-- On the imaginary axis the same split holds: after removing the cut-dependent leading term,
  the residue is `ζ(it)`. Dividing the whole sum by `N` turns this residue into the `ζ(it)/N`
  correction to the normalised coherence. -/
  critical_coherence :
    ∀ {t : ℝ}, t ≠ 0 →
      Tendsto (fun N =>
            cutoffWeightedTSum φ N (I * t) -
              (N : ℂ) ^ (1 - I * t) * φ_tilde (1 - I * t) -
              riemannZeta (I * t))
          atTop (𝓝 0)

theorem cut_independent_residue_premise {φ ψ : ℝ → ℝ} {φt ψt : ℂ → ℂ}
    (P : CutIndependentResiduePremise φ φt) (Q : CutIndependentResiduePremise ψ ψt)
    {s : ℂ} (hs : 1 < s.re) :
    Tendsto (fun N => cutoffWeightedTSum φ N s - (N : ℂ) ^ (1 - s) * φt (1 - s)) atTop
        (𝓝 (riemannZeta s)) ∧
      Tendsto (fun N => cutoffWeightedTSum ψ N s - (N : ℂ) ^ (1 - s) * ψt (1 - s)) atTop
        (𝓝 (riemannZeta s)) :=
  ⟨P.asymptotic hs, Q.asymptotic hs⟩

/-- The cut-independent residue value is `ζ(s)` and does not depend on which cutoff satisfies the
premise. -/
theorem cut_residue_independent_of_premise {φ ψ : ℝ → ℝ} {φt ψt : ℂ → ℂ}
    (P : CutIndependentResiduePremise φ φt) (Q : CutIndependentResiduePremise ψ ψt)
    {s : ℂ} (hs : 1 < s.re) :
    ∃ r : ℂ, r = riemannZeta s ∧
      Tendsto (fun N => cutoffWeightedTSum φ N s - (N : ℂ) ^ (1 - s) * φt (1 - s)) atTop (𝓝 r) ∧
        Tendsto (fun N => cutoffWeightedTSum ψ N s - (N : ℂ) ^ (1 - s) * ψt (1 - s)) atTop (𝓝 r) := by
  refine ⟨riemannZeta s, rfl, ?_, ?_⟩
  · exact P.asymptotic hs
  · exact Q.asymptotic hs

/-- **CONDITIONAL** on `critical_coherence`: on the imaginary axis the cut-independent residue is
`ζ(it)`; in the normalised coherence (the sum divided by `N`) it appears as a `ζ(it)/N` term.
Whether the cut-dependent leading term keeps a `1/t` (Newtonian) tail depends on the profile:
only a profile with an edge does; smooth profiles decay faster than any power (see
`Unification.CoherenceEdgeLaw`). -/
theorem gravity_coherence_correction {φ : ℝ → ℝ} {φt : ℂ → ℂ}
    (P : CutIndependentResiduePremise φ φt) {t : ℝ} (ht : t ≠ 0) :
    Tendsto (fun N =>
          cutoffWeightedTSum φ N (I * t) - (N : ℂ) ^ (1 - I * t) * φt (1 - I * t) -
            riemannZeta (I * t))
        atTop (𝓝 0) :=
  P.critical_coherence ht


end Unification.ZetaResidue