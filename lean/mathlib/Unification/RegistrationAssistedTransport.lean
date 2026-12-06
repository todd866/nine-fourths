import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Matrix.Mul
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic
import Mathlib.Topology.Algebra.Order.Field
import Unification.Dequantization
import Unification.MeasurementAsErasure
import Unification.Registration
import Unification.ThresholdRecord

/-!
# Registration-Assisted Transport, Rate Turnovers, and Paid Proofreading

This module formalises five physical-chemistry and biophysics mechanisms grounded in the spine's
finite-dimensional pinching
(`Unification.MeasurementAsErasure`), ring vs. zero-sum-free dequantisation
(`Unification.Dequantization`), threshold-record stochastic resonance
(`Unification.ThresholdRecord`), and Landauer registration accounting (`Unification.Registration`).

## Contents

1. **Unimodal Rational Turnover Engine (`rationalTurnover`, Section 1):**
   For any `α > 0`, `A > 0`, `B ≥ 0`, `C > 0`, proves that `R(x) = α x / (A + B x + C x^2)`
   vanishes at `x = 0`, is strictly positive for `x > 0`, decays to `0` as `x → ∞`, is strictly
   increasing on `[0, √(A/C)]`, strictly decreasing on `[√(A/C), ∞)`, and attains its unique strict
   global maximum on `[0, ∞)` at `x* = √(A/C)` with peak `α / (B + 2 √(A C))`.
2. **Part (a) — Environment-Assisted Quantum Transport (ENAQT, Section 2):**
   - **Three-site Λ-network with dark state and Haken–Strobl pure dephasing** (`threeSiteHam`,
     `darkVec`, `darkState`, `hakenStroblDeph`): in the purely unitary regime (`γ = 0`), the
     antisymmetric superposition `|ψ_-⟩ = (|0⟩ - |1⟩)/√2` undergoes exact destructive interference
     (`threeSiteHam J *ᵥ darkVec = 0`, commutator `= 0`, relying on `¬ ZeroSumFree ℂ`), so zero
     population reaches trap site `2`. Site-basis Haken–Strobl dephasing
     `γ • (pinch id ρ - ρ)` (built directly from `MeasurementAsErasure.pinch`) destroys the dark
     state (`dark_state_pinch_strict_purity_drop`, bright-state pumping `+γ/2`), unlocking
     transport. The exact integrated Lindblad transfer efficiency `threeSiteEfficiency J κ Γ γ`
     satisfies the exact integrated population-balance equations, vanishes at `γ = 0`, decays as
     `O(1/γ) → 0` as `γ → ∞` (quantum Zeno freezing), and has a unique strict interior maximum at
     intermediate `γ* = threeSiteOptGamma J κ Γ`.
   - **Exact Lorentzian incoherent hopping rate** (`enaqtLorentzian J Δ γ = 2 J^2 γ / (γ^2 + Δ^2)`):
     zero at `γ = 0`, unique strict maximum `J^2 / |Δ|` at `γ = |Δ|`, and Zeno asymptote
     `γ * enaqtLorentzian J Δ γ → 2 J^2` as `γ → ∞`.
   - **Radical-pair Haberkorn quantum Zeno suppression** (`radicalPairTripletYield`): singlet
     recombination `k_S → ∞` drives triplet product yield to `0`.
3. **Part (b) — Kramers Rate Theory and Turnover (Section 3):**
   - Exact Kramers spatial-diffusion prefactor `kramersSD ω_b γ` (`< 1` below TST, Smoluchowski
     asymptote `γ * kramersSD ω_b γ → ω_b` as `γ → ∞`).
   - Solvable Kramers turnover interpolation `kramersTurnover k_tst c_ed c_sd γ` matching both
     low-friction energy-diffusion (`k(γ)/γ → k_tst * c_ed`) and high-friction spatial-diffusion
     (`γ * k(γ) → k_tst * c_sd`) asymptotes, strictly below `k_tst`, with unique strict interior
     maximum at `γ* = √(c_sd / c_ed)`.
   - Barrier crossing registered via `ThresholdRecord.threshold`.
4. **Part (c) — Marcus Electron-Transfer Rate and Inverted Region (Section 4):**
   - `marcusRate A lam kT dG = A * exp(-(dG + lam)^2 / (4 * lam * kT))`: unique strict global
     maximum `A` at `dG = -lam`, strictly decreasing in both the normal (`dG > -lam`) and
     inverted (`dG < -lam`) regions, decaying to `0` at both `dG → -∞` and `dG → +∞`.
   - Companion reorganisation-energy profile `marcusLambdaProfile dG kT lam` showing a two-sided
     bath-coupling optimum at `lam = -dG` for exergonic `dG < 0`.
5. **Part (d) — Kinetic Proofreading and Thermodynamic Cost (Section 5):**
   - Equilibrium floor `eqError D kT = exp(-D / kT)` and `m`-stage Hopfield floor
     `hopfieldError D kT m = (eqError D kT)^(m + 1)` (`= f_eq^2` at `m = 1`), decaying
     geometrically in `m`.
   - Exact finite-drive Ehrenberg–Blomberg 1-step proofreading floor `drivenErrorFloor f_eq kT dmu`:
     equals `f_eq` at `dmu = 0`, strictly exceeds `f_eq^2`, strictly decreases below `f_eq` iff
     `dmu > 0`, and enforces both the universal Boltzmann drive bound `kT * log (f_eq / f) ≤ dmu`
     and the sharp Ehrenberg–Blomberg dissipation lower bound.
   - Certainty-front & `Registration.Registrar` link: `m` paid irreversible checks incur Landauer
     heat `≥ m * kT * log 2` while reducing error geometrically as `f_eq^(m + 1)`.
6. **Part (e) — Unified Interior-Optimum Principle & Spine Link (Section 6):**
   - Packages the shared two-sided decay and strict interior maximum (`HasInteriorOptimumOnIoi`,
     `HasInteriorOptimumOnReal`) across ENAQT, Kramers turnover, Marcus electron transfer, an
     entanglement-bubble coupling profile `g * exp(-c * g^2)`, and the spine's existing
     near-threshold stochastic-resonance optimum (`Unification.ThresholdRecord.twoPointInformation`).

## Physics Identifications (CONJECTURE)

- **CONJECTURE (ENAQT as partial dequantisation):** `γ = 0` is the complex-ring regime
  (`¬ ZeroSumFree ℂ`, destructive phase cancellation / dark states); `γ → ∞` is the fully
  registered site-pinched regime (`MeasurementAsErasure.pinch`, classical `ℝ≥0` populations,
  Zeno freezing); the transport optimum sits in between at partial dequantisation.
- **CONJECTURE (Kramers reaction = threshold registration):** Barrier escape across `E_b` is a
  threshold registration (`ThresholdRecord.threshold`). Too little bath coupling starves the
  coordinate of thermal energy; too much bath coupling arrests crossing by viscous drag.
- **CONJECTURE (Marcus impedance matching):** Matching driving force `-ΔG°` to reorganisation
  energy `λ` matches the transition energy to the bath's reorganisation capacity; over-driving
  past `λ` degrades registration rate (inverted region).
- **CONJECTURE (Proofreading = certainty front of paid checks):** Each irreversible proofreading
  cycle is a paid registration (`Registration.Registrar`), driving copying error down geometrically
  in the number of paid checks just as the certainty front drives majority-vote error down
  exponentially in the number of independent registrations.
- **CONJECTURE (Shared interior-optimum shape):** ENAQT, Kramers turnover, Marcus transfer,
  near-threshold stochastic resonance (`ThresholdRecord`), and the intermediate-coupling
  entanglement bubble (`Unification.EntanglementSharedStructure`) share one structural trade-off: too little
  coupling leaves the system trapped/isolated, too much coupling over-registers/freezes it.

## Primary Sources

- **ENAQT & FMO:** G. S. Engel et al., *Nature* **446**, 782 (2007), `10.1038/nature05678`;
  H.-G. Duan et al., *PNAS* **114**, 8493 (2017), `10.1073/pnas.1702261114`;
  H. Haken & G. Strobl, *Z. Physik* **262**, 135 (1973), `10.1007/BF01399723`;
  M. B. Plenio & S. F. Huelga, *New J. Phys.* **10**, 113019 (2008), `10.1088/1367-2630/10/11/113019`;
  M. Mohseni et al., *J. Chem. Phys.* **129**, 174106 (2008), `10.1063/1.3002335`;
  P. Rebentrost et al., *New J. Phys.* **11**, 033003 (2009), `10.1088/1367-2630/11/3/033003`;
  C. Maier et al., *Phys. Rev. Lett.* **122**, 050501 (2019), `10.1103/PhysRevLett.122.050501`;
  A. Potočnik et al., *Nat. Commun.* **9**, 904 (2018), `10.1038/s41467-018-03312-x`.
- **Kramers:** H. A. Kramers, *Physica* **7**, 284 (1940), `10.1016/S0031-8914(40)90098-2`;
  E. Pollak, H. Grabert & P. Hänggi, *J. Chem. Phys.* **91**, 4073 (1989), `10.1063/1.456837`;
  P. Hänggi, P. Talkner & M. Borkovec, *Rev. Mod. Phys.* **62**, 251 (1990), `10.1103/RevModPhys.62.251`;
  L. Rondin et al., *Nat. Nanotechnol.* **12**, 1130 (2017), `10.1038/nnano.2017.198`.
- **Marcus:** R. A. Marcus, *J. Chem. Phys.* **24**, 966 (1956), `10.1063/1.1742723`;
  J. R. Miller, L. T. Calcaterra & G. L. Closs, *J. Am. Chem. Soc.* **106**, 3047 (1984),
  `10.1021/ja00322a058`.
- **Kinetic Proofreading:** J. J. Hopfield, *PNAS* **71**, 4135 (1974), `10.1073/pnas.71.10.4135`;
  J. Ninio, *Biochimie* **57**, 587 (1975), `10.1016/S0300-9084(75)80139-8`;
  C. H. Bennett, *"Dissipation-error tradeoff in proofreading"*, vol. **11**, pp. 85–91 (1979), `10.1016/0303-2647(79)90003-0`;
  M. Ehrenberg & C. Blomberg, *Biophys. J.* **31**, 333 (1980), `10.1016/S0006-3495(80)85063-6`;
  A. Murugan, D. A. Huse & S. Leibler, *PNAS* **109**, 12034 (2012), `10.1073/pnas.1119911109`.
- **Radical Pairs:** R. Haberkorn, *Mol. Phys.* **32**, 1491 (1976), `10.1080/00268977600102851`;
  I. K. Kominis, *Phys. Rev. E* **80**, 056115 (2009), `10.1103/PhysRevE.80.056115`;
  J. A. Jones & P. J. Hore, *Chem. Phys. Lett.* **488**, 90 (2010), `10.1016/j.cplett.2010.01.063`;
  P. J. Hore & H. Mouritsen, *Annu. Rev. Biophys.* **45**, 299 (2016),
  `10.1146/annurev-biophys-032116-094545`.
-/

namespace Unification.RegistrationAssistedTransport

open Filter Finset Matrix Set Topology
open scoped BigOperators NNReal ComplexOrder

noncomputable section

/-! ## Section 1: Unimodal Rational Turnover Engine -/

section RationalTurnover

/-- Generic two-sided rational turnover function `R(x) = α x / (A + B x + C x^2)`.
Captures Lorentzian ENAQT (`B = 0`), the exact 3-site Haken–Strobl transfer efficiency,
and the solvable Kramers turnover interpolation in one algebraic family. -/
def rationalTurnover (α A B C x : ℝ) : ℝ :=
  α * x / (A + B * x + C * x ^ 2)

/-- Denominator positivity for `A > 0, B ≥ 0, C > 0` and `x ≥ 0`. -/
theorem rationalTurnover_denom_pos {A B C x : ℝ}
    (hA : 0 < A) (hB : 0 ≤ B) (hC : 0 < C) (hx : 0 ≤ x) :
    0 < A + B * x + C * x ^ 2 := by
  have h1 : 0 ≤ B * x := mul_nonneg hB hx
  have h2 : 0 ≤ C * x ^ 2 := mul_nonneg hC.le (sq_nonneg x)
  linarith

/-- Vanishing at zero coupling: `R(0) = 0`. -/
@[simp]
theorem rationalTurnover_zero (α A B C : ℝ) : rationalTurnover α A B C 0 = 0 := by
  simp [rationalTurnover]

/-- Strictly positive rate for every positive parameter `x > 0`. -/
theorem rationalTurnover_pos {α A B C x : ℝ}
    (hα : 0 < α) (hA : 0 < A) (hB : 0 ≤ B) (hC : 0 < C) (hx : 0 < x) :
    0 < rationalTurnover α A B C x :=
  div_pos (mul_pos hα hx) (rationalTurnover_denom_pos hA hB hC hx.le)

/-- Optimal interior parameter `x* = √(A / C)`. -/
def rationalTurnoverOpt (A C : ℝ) : ℝ :=
  Real.sqrt (A / C)

/-- The optimal parameter `x* = √(A / C)` is strictly positive when `A, C > 0`. -/
theorem rationalTurnoverOpt_pos {A C : ℝ} (hA : 0 < A) (hC : 0 < C) :
    0 < rationalTurnoverOpt A C :=
  Real.sqrt_pos.mpr (div_pos hA hC)

/-- Exact peak value at `x* = √(A / C)`: `R(x*) = α / (B + 2 √(A C))`. -/
theorem rationalTurnover_at_opt {α A B C : ℝ}
    (hA : 0 < A) (hB : 0 ≤ B) (hC : 0 < C) :
    rationalTurnover α A B C (rationalTurnoverOpt A C) =
      α / (B + 2 * Real.sqrt (A * C)) := by
  have hx : 0 < rationalTurnoverOpt A C := rationalTurnoverOpt_pos hA hC
  have hxsq : (rationalTurnoverOpt A C) ^ 2 = A / C := Real.sq_sqrt (div_pos hA hC).le
  have hAC : Real.sqrt (A * C) = C * rationalTurnoverOpt A C := by
    rw [rationalTurnoverOpt, Real.sqrt_div hA.le]
    have hCsq : C = Real.sqrt C * Real.sqrt C := (Real.mul_self_sqrt hC.le).symm
    rw [Real.sqrt_mul hA.le]
    field_simp [(Real.sqrt_pos.mpr hC).ne']
    linarith [Real.mul_self_sqrt hC.le]
  have hden :
      A + B * rationalTurnoverOpt A C + C * (rationalTurnoverOpt A C) ^ 2 =
        (B + 2 * Real.sqrt (A * C)) * rationalTurnoverOpt A C := by
    rw [hxsq, mul_div_cancel₀ _ hC.ne', hAC]
    have hAeq : C * (rationalTurnoverOpt A C) ^ 2 = A := by
      rw [hxsq, mul_div_cancel₀ _ hC.ne']
    nlinarith
  have hpos : 0 < B + 2 * Real.sqrt (A * C) := by
    have : 0 < Real.sqrt (A * C) := Real.sqrt_pos.mpr (mul_pos hA hC)
    linarith
  unfold rationalTurnover
  rw [hden]
  field_simp [hx.ne', hpos.ne']

/-- Exact difference identity comparing `R(x*)` and `R(x)`:
`R(x*) - R(x) = α (C x - √(A C))^2 / (C (B + 2 √(A C)) (A + B x + C x^2))`.
This algebraic square immediately yields strict global optimality at `x* = √(A / C)`. -/
theorem rationalTurnover_sub_eq_sq {α A B C x : ℝ}
    (hA : 0 < A) (hB : 0 ≤ B) (hC : 0 < C) (hx : 0 ≤ x) :
    rationalTurnover α A B C (rationalTurnoverOpt A C) - rationalTurnover α A B C x =
      α * (C * x - Real.sqrt (A * C)) ^ 2 /
        (C * (B + 2 * Real.sqrt (A * C)) * (A + B * x + C * x ^ 2)) := by
  rw [rationalTurnover_at_opt hA hB hC]
  unfold rationalTurnover
  have hden1 : 0 < B + 2 * Real.sqrt (A * C) := by
    have : 0 < Real.sqrt (A * C) := Real.sqrt_pos.mpr (mul_pos hA hC)
    linarith
  have hden2 : 0 < A + B * x + C * x ^ 2 := rationalTurnover_denom_pos hA hB hC hx
  have hsq : (Real.sqrt (A * C)) ^ 2 = A * C := Real.sq_sqrt (mul_pos hA hC).le
  field_simp [hC.ne', hden1.ne', hden2.ne']
  linear_combination -α * hsq

/-- Global upper bound on `[0, ∞)`: `R(x) ≤ R(x*)`. -/
theorem rationalTurnover_le_opt {α A B C x : ℝ}
    (hα : 0 < α) (hA : 0 < A) (hB : 0 ≤ B) (hC : 0 < C) (hx : 0 ≤ x) :
    rationalTurnover α A B C x ≤ rationalTurnover α A B C (rationalTurnoverOpt A C) := by
  have hdiff := rationalTurnover_sub_eq_sq (α := α) hA hB hC hx
  have hden : 0 < C * (B + 2 * Real.sqrt (A * C)) * (A + B * x + C * x ^ 2) := by
    have h1 : 0 < B + 2 * Real.sqrt (A * C) := by
      have : 0 < Real.sqrt (A * C) := Real.sqrt_pos.mpr (mul_pos hA hC)
      linarith
    exact mul_pos (mul_pos hC h1) (rationalTurnover_denom_pos hA hB hC hx)
  have hnn : 0 ≤ α * (C * x - Real.sqrt (A * C)) ^ 2 /
      (C * (B + 2 * Real.sqrt (A * C)) * (A + B * x + C * x ^ 2)) :=
    div_nonneg (mul_nonneg hα.le (sq_nonneg _)) hden.le
  linarith

/-- Strict global maximum at `x* = √(A / C)`: for any `x ≥ 0` with `x ≠ x*`, `R(x) < R(x*)`. -/
theorem rationalTurnover_lt_opt_of_ne {α A B C x : ℝ}
    (hα : 0 < α) (hA : 0 < A) (hB : 0 ≤ B) (hC : 0 < C) (hx : 0 ≤ x)
    (hne : x ≠ rationalTurnoverOpt A C) :
    rationalTurnover α A B C x < rationalTurnover α A B C (rationalTurnoverOpt A C) := by
  have hdiff := rationalTurnover_sub_eq_sq (α := α) hA hB hC hx
  have hAC : Real.sqrt (A * C) = C * rationalTurnoverOpt A C := by
    rw [rationalTurnoverOpt, Real.sqrt_div hA.le, Real.sqrt_mul hA.le]
    field_simp [(Real.sqrt_pos.mpr hC).ne']
    linarith [Real.mul_self_sqrt hC.le]
  have hne_sub : C * x - Real.sqrt (A * C) ≠ 0 := by
    rw [hAC]
    intro h0
    have : C * (x - rationalTurnoverOpt A C) = 0 := by linarith
    rcases mul_eq_zero.mp this with hC0 | hsub0
    · exact hC.ne' hC0
    · exact hne (sub_eq_zero.mp hsub0)
  have hden : 0 < C * (B + 2 * Real.sqrt (A * C)) * (A + B * x + C * x ^ 2) := by
    have h1 : 0 < B + 2 * Real.sqrt (A * C) := by
      have : 0 < Real.sqrt (A * C) := Real.sqrt_pos.mpr (mul_pos hA hC)
      linarith
    exact mul_pos (mul_pos hC h1) (rationalTurnover_denom_pos hA hB hC hx)
  have hpos : 0 < α * (C * x - Real.sqrt (A * C)) ^ 2 /
      (C * (B + 2 * Real.sqrt (A * C)) * (A + B * x + C * x ^ 2)) :=
    div_pos (mul_pos hα (sq_pos_of_ne_zero hne_sub)) hden
  linarith

/-- Exact comparison identity between two points `x₁, x₂ ≥ 0`:
`R(x₂) - R(x₁) = α (x₂ - x₁) (A - C x₁ x₂) / ((A + B x₁ + C x₁^2) (A + B x₂ + C x₂^2))`. -/
theorem rationalTurnover_sub_pair {α A B C x₁ x₂ : ℝ}
    (hA : 0 < A) (hB : 0 ≤ B) (hC : 0 < C) (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) :
    rationalTurnover α A B C x₂ - rationalTurnover α A B C x₁ =
      α * (x₂ - x₁) * (A - C * x₁ * x₂) /
        ((A + B * x₁ + C * x₁ ^ 2) * (A + B * x₂ + C * x₂ ^ 2)) := by
  have hd1 := rationalTurnover_denom_pos hA hB hC hx₁
  have hd2 := rationalTurnover_denom_pos hA hB hC hx₂
  unfold rationalTurnover
  field_simp [hd1.ne', hd2.ne']
  ring

/-- Strictly increasing below the optimum (`0 ≤ x₁ < x₂ ≤ √(A / C)`). -/
theorem rationalTurnover_strictMonoOn_below {α A B C : ℝ}
    (hα : 0 < α) (hA : 0 < A) (hB : 0 ≤ B) (hC : 0 < C) :
    StrictMonoOn (rationalTurnover α A B C) (Icc 0 (rationalTurnoverOpt A C)) := by
  intro x₁ hx₁ x₂ hx₂ hlt
  have hpair := rationalTurnover_sub_pair (α := α) hA hB hC hx₁.1 hx₂.1
  have hprod : x₁ * x₂ < A / C := by
    have hopt_sq : (rationalTurnoverOpt A C) ^ 2 = A / C := Real.sq_sqrt (div_pos hA hC).le
    have hopt_pos : 0 < rationalTurnoverOpt A C := rationalTurnoverOpt_pos hA hC
    have hx₂_pos : 0 < x₂ := lt_of_le_of_lt hx₁.1 hlt
    calc
      x₁ * x₂ < x₂ * x₂ := mul_lt_mul_of_pos_right hlt hx₂_pos
      _ ≤ rationalTurnoverOpt A C * rationalTurnoverOpt A C :=
            mul_le_mul hx₂.2 hx₂.2 hx₂.1 hopt_pos.le
      _ = A / C := by rw [← sq, hopt_sq]
  have hAC_pos : 0 < A - C * x₁ * x₂ := by
    have := mul_lt_mul_of_pos_left hprod hC
    rw [mul_div_cancel₀ _ hC.ne'] at this
    linarith
  have hd1 := rationalTurnover_denom_pos hA hB hC hx₁.1
  have hd2 := rationalTurnover_denom_pos hA hB hC hx₂.1
  have hpos : 0 < α * (x₂ - x₁) * (A - C * x₁ * x₂) /
      ((A + B * x₁ + C * x₁ ^ 2) * (A + B * x₂ + C * x₂ ^ 2)) :=
    div_pos (mul_pos (mul_pos hα (sub_pos.mpr hlt)) hAC_pos) (mul_pos hd1 hd2)
  linarith

/-- Strictly decreasing above the optimum (`√(A / C) ≤ x₁ < x₂`). -/
theorem rationalTurnover_strictAntiOn_above {α A B C : ℝ}
    (hα : 0 < α) (hA : 0 < A) (hB : 0 ≤ B) (hC : 0 < C) :
    StrictAntiOn (rationalTurnover α A B C) (Ici (rationalTurnoverOpt A C)) := by
  intro x₁ hx₁ x₂ hx₂ hlt
  have hopt_pos : 0 < rationalTurnoverOpt A C := rationalTurnoverOpt_pos hA hC
  have hx₁_pos : 0 < x₁ := lt_of_lt_of_le hopt_pos hx₁
  have hx₂_pos : 0 < x₂ := lt_trans hx₁_pos hlt
  have hpair := rationalTurnover_sub_pair (α := α) hA hB hC hx₁_pos.le hx₂_pos.le
  have hprod : A / C < x₁ * x₂ := by
    have hopt_sq : (rationalTurnoverOpt A C) ^ 2 = A / C := Real.sq_sqrt (div_pos hA hC).le
    calc
      A / C = rationalTurnoverOpt A C * rationalTurnoverOpt A C := by rw [← sq, hopt_sq]
      _ ≤ x₁ * x₁ := mul_le_mul hx₁ hx₁ hopt_pos.le hx₁_pos.le
      _ < x₁ * x₂ := mul_lt_mul_of_pos_left hlt hx₁_pos
  have hAC_neg : A - C * x₁ * x₂ < 0 := by
    have := mul_lt_mul_of_pos_left hprod hC
    rw [mul_div_cancel₀ _ hC.ne'] at this
    linarith
  have hd1 := rationalTurnover_denom_pos hA hB hC hx₁_pos.le
  have hd2 := rationalTurnover_denom_pos hA hB hC hx₂_pos.le
  have hneg : α * (x₂ - x₁) * (A - C * x₁ * x₂) /
      ((A + B * x₁ + C * x₁ ^ 2) * (A + B * x₂ + C * x₂ ^ 2)) < 0 :=
    div_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (mul_pos hα (sub_pos.mpr hlt)) hAC_neg) (mul_pos hd1 hd2)
  linarith

/-- Low-parameter linear slope asymptote: `R(x) / x → α / A` as `x → 0+`. -/
theorem rationalTurnover_tendsto_low_slope {α A B C : ℝ} (hA : 0 < A) :
    Tendsto (fun x => rationalTurnover α A B C x / x) (nhdsWithin 0 (Ioi 0)) (nhds (α / A)) := by
  have heq :
      (fun x => rationalTurnover α A B C x / x) =ᶠ[nhdsWithin 0 (Ioi 0)]
        (fun x => α / (A + B * x + C * x ^ 2)) := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hxne : x ≠ 0 := ne_of_gt hx
    unfold rationalTurnover
    field_simp [hxne]
  rw [tendsto_congr' heq]
  have hden : Tendsto (fun x : ℝ => A + B * x + C * x ^ 2) (nhdsWithin 0 (Ioi 0)) (nhds A) := by
    have h0 : Tendsto (fun x : ℝ => A + B * x + C * x ^ 2) (nhds 0)
        (nhds (A + B * 0 + C * 0 ^ 2)) :=
      (tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_id)).add
        (tendsto_const_nhds.mul (tendsto_id.pow 2))
    simpa using h0.mono_left nhdsWithin_le_nhds
  exact tendsto_const_nhds.div hden hA.ne'

/-- High-parameter inverse asymptote: `x * R(x) → α / C` as `x → ∞`. -/
theorem rationalTurnover_tendsto_high_asymptote {α A B C : ℝ} (hC : 0 < C) :
    Tendsto (fun x => x * rationalTurnover α A B C x) atTop (nhds (α / C)) := by
  have heq :
      (fun x => x * rationalTurnover α A B C x) =ᶠ[atTop]
        (fun x => α / (A * (x⁻¹) ^ 2 + B * x⁻¹ + C)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    unfold rationalTurnover
    field_simp [hx.ne']
  rw [tendsto_congr' heq]
  have hinv : Tendsto (fun x : ℝ => x⁻¹) atTop (nhds (0 : ℝ)) := tendsto_inv_atTop_zero
  have hden : Tendsto (fun x : ℝ => A * (x⁻¹) ^ 2 + B * x⁻¹ + C) atTop (nhds C) := by
    have h1 : Tendsto (fun x : ℝ => A * (x⁻¹) ^ 2) atTop (nhds (A * 0 ^ 2)) :=
      tendsto_const_nhds.mul (hinv.pow 2)
    have h2 : Tendsto (fun x : ℝ => B * x⁻¹) atTop (nhds (B * 0)) :=
      tendsto_const_nhds.mul hinv
    simpa using (h1.add h2).add tendsto_const_nhds
  exact tendsto_const_nhds.div hden hC.ne'

/-- High-parameter vanishing (Zeno / overdamped arrest): `R(x) → 0` as `x → ∞`. -/
theorem rationalTurnover_tendsto_atTop_zero {α A B C : ℝ} (hC : 0 < C) :
    Tendsto (rationalTurnover α A B C) atTop (nhds 0) := by
  have heq :
      rationalTurnover α A B C =ᶠ[atTop]
        (fun x => x⁻¹ * (x * rationalTurnover α A B C x)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    field_simp [hx.ne']
  rw [tendsto_congr' heq]
  simpa using tendsto_inv_atTop_zero.mul (rationalTurnover_tendsto_high_asymptote (α := α) (A := A) (B := B) hC)

end RationalTurnover

/-! ## Section 2: Part (a) — Environment-Assisted Quantum Transport (ENAQT)

We formalise two tightly linked ENAQT models:
1. **Lorentzian incoherent hopping rate** (`enaqtLorentzian`, Rebentrost et al. 2009):
   `k(γ) = 2 J^2 γ / (γ^2 + Δ^2)` — zero at `γ = 0`, maximal at `γ = |Δ|`, Zeno `2 J^2 / γ → 0`.
2. **Explicit 3-site Λ-network with dark state and Haken–Strobl pure dephasing** (Plenio & Huelga
   2008; Caruso et al. 2009; Haken & Strobl 1973): sites `0, 1` couple symmetrically with amplitude
   `J` to trap site `2`. At `γ = 0` (`¬ ZeroSumFree ℂ`), destructive interference traps the
   antisymmetric state `|ψ_-⟩ = (|0⟩ - |1⟩)/√2` with zero flux to site `2`. Site-basis pinching
   (`MeasurementAsErasure.pinch id`) breaks the dark state and unlocks transport; solving the exact
   integrated Lindblad population balance yields `threeSiteEfficiency J κ Γ γ`, which vanishes at
   `γ = 0`, peaks at `γ* = threeSiteOptGamma J κ Γ`, and vanishes as `O(1/γ)` as `γ → ∞`.
3. **Radical-pair Haberkorn quantum Zeno suppression** (`radicalPairTripletYield`, Haberkorn 1976;
   Kominis 2009; Jones & Hore 2010): fast singlet recombination `k_S → ∞` freezes singlet–triplet
   conversion and drives triplet product yield to `0`.
-/

section ENAQT

/-- **Lorentzian incoherent hopping rate** between two detuned sites (energy gap `Δ`, coherent
coupling `J`, pure-dephasing rate `γ`, Rebentrost et al. 2009):
`k_Lor(γ) = 2 J^2 γ / (γ^2 + Δ^2)`. -/
def enaqtLorentzian (J Δ γ : ℝ) : ℝ :=
  2 * J ^ 2 * γ / (Δ ^ 2 + γ ^ 2)

/-- `enaqtLorentzian` is an instance of `rationalTurnover` with `α = 2 J^2, A = Δ^2, B = 0, C = 1`. -/
theorem enaqtLorentzian_eq_rationalTurnover (J Δ γ : ℝ) :
    enaqtLorentzian J Δ γ = rationalTurnover (2 * J ^ 2) (Δ ^ 2) 0 1 γ := by
  simp [enaqtLorentzian, rationalTurnover]

/-- Zero dephasing gives zero incoherent transfer rate across a detuned dimer. -/
theorem enaqtLorentzian_zero (J Δ : ℝ) : enaqtLorentzian J Δ 0 = 0 := by
  simp [enaqtLorentzian]

/-- For nonzero coupling `J ≠ 0` and detuning `Δ ≠ 0`, `enaqtLorentzian` attains its unique strict
global maximum `J^2 / |Δ|` at `γ = |Δ|`, and decays as `2 J^2 / γ → 0` (quantum Zeno freezing). -/
theorem enaqtLorentzian_turnover {J Δ : ℝ} (hJ : J ≠ 0) (hΔ : Δ ≠ 0) :
    enaqtLorentzian J Δ 0 = 0 ∧
      enaqtLorentzian J Δ |Δ| = J ^ 2 / |Δ| ∧
      0 < enaqtLorentzian J Δ |Δ| ∧
      (∀ γ, 0 ≤ γ → γ ≠ |Δ| → enaqtLorentzian J Δ γ < enaqtLorentzian J Δ |Δ|) ∧
      Tendsto (fun γ => γ * enaqtLorentzian J Δ γ) atTop (nhds (2 * J ^ 2)) ∧
      Tendsto (enaqtLorentzian J Δ) atTop (nhds 0) := by
  have hα : 0 < 2 * J ^ 2 := by positivity
  have hA : 0 < Δ ^ 2 := sq_pos_of_ne_zero hΔ
  have hopt : rationalTurnoverOpt (Δ ^ 2) 1 = |Δ| := by
    simp [rationalTurnoverOpt, Real.sqrt_sq_eq_abs]
  have hat : enaqtLorentzian J Δ |Δ| = J ^ 2 / |Δ| := by
    unfold enaqtLorentzian
    field_simp [(abs_pos.mpr hΔ).ne']
    rw [sq_abs]
    ring
  refine ⟨enaqtLorentzian_zero J Δ, hat, ?_, ?_, ?_, ?_⟩
  · rw [hat]; exact div_pos (sq_pos_of_ne_zero hJ) (abs_pos.mpr hΔ)
  · intro γ hγ hne
    rw [enaqtLorentzian_eq_rationalTurnover, enaqtLorentzian_eq_rationalTurnover, ← hopt]
    exact rationalTurnover_lt_opt_of_ne hα hA le_rfl one_pos hγ (by rwa [hopt])
  · have hfn : (fun γ => γ * enaqtLorentzian J Δ γ) =
        (fun γ => γ * rationalTurnover (2 * J ^ 2) (Δ ^ 2) 0 1 γ) :=
      funext fun γ => by rw [enaqtLorentzian_eq_rationalTurnover]
    rw [hfn]
    simpa using
      rationalTurnover_tendsto_high_asymptote (α := 2 * J ^ 2) (A := Δ ^ 2) (B := 0) one_pos
  · have hfn : enaqtLorentzian J Δ = rationalTurnover (2 * J ^ 2) (Δ ^ 2) 0 1 :=
      funext fun γ => enaqtLorentzian_eq_rationalTurnover J Δ γ
    rw [hfn]
    exact rationalTurnover_tendsto_atTop_zero (α := 2 * J ^ 2) (A := Δ ^ 2) (B := 0) one_pos

/-! ### Three-Site Λ-Network: Dark State, Destructive Interference, and Haken–Strobl Dephasing -/

/-- Tight-binding Hamiltonian for the symmetric 3-site Λ-network: donor sites `0, 1` couple with
equal real amplitude `J` to trap site `2`, with zero detuning. -/
def threeSiteHam (J : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![(0 : ℂ), 0, (J : ℂ);
     0, 0, (J : ℂ);
     (J : ℂ), (J : ℂ), 0]

/-- The 3-site Λ-network Hamiltonian is Hermitian. -/
theorem threeSiteHam_isHermitian (J : ℝ) : (threeSiteHam J).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [threeSiteHam, Matrix.conjTranspose_apply]

/-- Antisymmetric dark state `|ψ_-⟩ = (|0⟩ - |1⟩) / √2` supported on donor sites `0, 1`. -/
def darkVec : Fin 3 → ℂ :=
  ![((1 / Real.sqrt 2 : ℝ) : ℂ), -((1 / Real.sqrt 2 : ℝ) : ℂ), 0]

/-- Symmetric bright state `|ψ_+⟩ = (|0⟩ + |1⟩) / √2` coupled to trap site `2`. -/
def brightVec : Fin 3 → ℂ :=
  ![((1 / Real.sqrt 2 : ℝ) : ℂ), ((1 / Real.sqrt 2 : ℝ) : ℂ), 0]

/-- Pure density matrix `ρ_- = |ψ_-⟩⟨ψ_-|` of the antisymmetric dark state. -/
def darkState : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j => darkVec i * star (darkVec j)

/-- Pure density matrix `ρ_+ = |ψ_+⟩⟨ψ_+|` of the symmetric bright state. -/
def brightState : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j => brightVec i * star (brightVec j)

/-- **Destructive interference in the ring regime (`γ = 0`):** the dark state is an exact zero
eigenstate of `threeSiteHam J`, because the two paths `0 → 2` and `1 → 2` carry opposite complex
amplitudes that cancel identically in `ℂ` (which fails `Dequantization.ZeroSumFree`). -/
theorem threeSiteHam_mulVec_darkVec (J : ℝ) :
    threeSiteHam J *ᵥ darkVec = 0 := by
  ext i
  fin_cases i <;> simp [threeSiteHam, darkVec, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- By contrast, the bright state couples constructively to trap site `2` with amplitude `√2 J`. -/
theorem threeSiteHam_mulVec_brightVec (J : ℝ) :
    (threeSiteHam J *ᵥ brightVec) 2 = ((Real.sqrt 2 * J : ℝ) : ℂ) := by
  simp only [threeSiteHam, brightVec, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  norm_num [Matrix.cons_val_zero, Matrix.cons_val_one]
  have h2 : (Real.sqrt 2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hreal : (J : ℝ) * (Real.sqrt 2)⁻¹ + (J : ℝ) * (Real.sqrt 2)⁻¹ = Real.sqrt 2 * J := by
    field_simp [h2]
    linear_combination -J * hsq
  exact_mod_cast hreal

/-- Matrix commutator `[H, ρ] = H ρ - ρ H`. -/
def commutator {n : ℕ} (H ρ : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  H * ρ - ρ * H

/-- At `γ = 0` (unitary evolution, no environmental registration), `darkState` commutes with
`threeSiteHam J` and is therefore an exact stationary state with zero trap-site population. -/
theorem commutator_threeSiteHam_darkState (J : ℝ) :
    commutator (threeSiteHam J) darkState = 0 ∧ darkState 2 2 = 0 := by
  have hHD : threeSiteHam J * darkState = 0 := by
    ext i j
    have hv := congrFun (threeSiteHam_mulVec_darkVec J) i
    simp only [Matrix.mul_apply, darkState, Matrix.of_apply, Matrix.zero_apply]
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hv
    simp_rw [← mul_assoc]
    rw [← Finset.sum_mul, hv, zero_mul]
  have hDH : darkState * threeSiteHam J = 0 := by
    have hHermD : darkStateᴴ = darkState := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [darkState, darkVec, Matrix.conjTranspose_apply, Matrix.of_apply]
    have hHermH : (threeSiteHam J)ᴴ = threeSiteHam J := (threeSiteHam_isHermitian J).eq
    calc
      darkState * threeSiteHam J = darkStateᴴ * (threeSiteHam J)ᴴ := by rw [hHermD, hHermH]
      _ = (threeSiteHam J * darkState)ᴴ := (Matrix.conjTranspose_mul _ _).symm
      _ = 0 := by rw [hHD, Matrix.conjTranspose_zero]
  refine ⟨by simp [commutator, hHD, hDH], by simp [darkState, darkVec]⟩

/-- Normalization and Hermiticity of `darkState` (unit trace, rank-1 projector). -/
theorem darkState_trace_and_sq :
    darkState.trace = 1 ∧ darkState * darkState = darkState ∧ darkState.IsHermitian := by
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have h2ne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hhalf : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (1 / 2 : ℂ) := by
    field_simp [h2ne]
    exact h2.symm
  refine ⟨?_, ?_, ?_⟩
  · simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_three, darkState, darkVec, Matrix.of_apply]
    simp [hhalf]
    norm_num
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [darkState, darkVec, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_three] <;>
      · field_simp [h2ne]; ring_nf; rw [h2]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [darkState, darkVec, Matrix.conjTranspose_apply, Matrix.of_apply]

/-- `darkState` is positive semidefinite (hence a valid `MeasurementAsErasure.DensityMatrix`). -/
theorem darkState_posSemidef : darkState.PosSemidef := by
  let v : Matrix (Fin 3) (Fin 1) ℂ := Matrix.of fun i _ => darkVec i
  have hfact : darkState = v * (1 : Matrix (Fin 1) (Fin 1) ℂ) * vᴴ := by
    ext i j
    simp [v, darkState, Matrix.mul_apply, Matrix.of_apply, Matrix.conjTranspose_apply]
  rw [hfact]
  exact Matrix.PosSemidef.one.mul_mul_conjTranspose_same v

/-- Packaged dark state as a `MeasurementAsErasure.DensityMatrix (Fin 3)`. -/
def darkDensity : MeasurementAsErasure.DensityMatrix (Fin 3) where
  mat := darkState
  posSemidef := darkState_posSemidef
  trace_eq_one := darkState_trace_and_sq.1

/-- **Haken–Strobl pure-dephasing GKSL generator** in the site basis (`blk = id`), expressed
directly via `MeasurementAsErasure.pinch`:
`L_deph(γ)(ρ) = γ (P_site(ρ) - ρ) = γ ∑_m (Π_m ρ Π_m - (1/2){Π_m, ρ})`. -/
def hakenStroblDeph (γ : ℝ) (ρ : Matrix (Fin 3) (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  (γ : ℂ) • (MeasurementAsErasure.pinch id ρ - ρ)

/-- The Haken–Strobl dephasing generator is trace-preserving (`Tr(L_deph(ρ)) = 0`). -/
theorem hakenStroblDeph_trace_zero (γ : ℝ) (ρ : Matrix (Fin 3) (Fin 3) ℂ) :
    (hakenStroblDeph γ ρ).trace = 0 := by
  simp [hakenStroblDeph, Matrix.trace_smul, Matrix.trace_sub, MeasurementAsErasure.pinch_trace]

/-- At strictly positive dephasing rate `γ > 0`, the kernel of `hakenStroblDeph γ` consists
precisely of site-diagonal (fully pinched) matrices. -/
theorem hakenStroblDeph_eq_zero_iff {γ : ℝ} (hγ : γ ≠ 0) (ρ : Matrix (Fin 3) (Fin 3) ℂ) :
    hakenStroblDeph γ ρ = 0 ↔ MeasurementAsErasure.IsBlockDiagonal id ρ := by
  rw [← MeasurementAsErasure.pinch_eq_self_iff id ρ]
  unfold hakenStroblDeph
  have hγc : (γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hγ
  constructor
  · intro h
    have hsub : MeasurementAsErasure.pinch id ρ - ρ = 0 := by
      have := (smul_eq_zero.mp h).resolve_left hγc
      exact this
    exact sub_eq_zero.mp hsub
  · intro h
    rw [h, sub_self, smul_zero]

/-- **Site-basis pinching breaks the dark state:**
1. `pinch id darkState = (1/2) (darkState + brightState)` (equal incoherent mixture of dark and
   bright states, killing the `-1/2` coherence between sites `0` and `1`),
2. `Tr((pinch id darkState)^2) = 1/2 < 1 = Tr(darkState^2)` (strict purity drop / erasure of
   off-diagonal phase, matching `MeasurementAsErasure.purity_pinch_lt_iff`),
3. Haken–Strobl dephasing pumps population out of `darkState` and into `brightState` at exact
   rate `γ / 2`: `Tr(brightState * hakenStroblDeph γ darkState) = γ / 2`. -/
theorem dephasing_breaks_dark_state (γ : ℝ) :
    MeasurementAsErasure.pinch id darkState =
        ((1 / 2 : ℂ) • darkState + (1 / 2 : ℂ) • brightState) ∧
      (MeasurementAsErasure.pinch id darkState * MeasurementAsErasure.pinch id darkState).trace =
        (1 / 2 : ℂ) ∧
      (brightState * hakenStroblDeph γ darkState).trace = ((γ / 2 : ℝ) : ℂ) := by
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have h2ne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hpinch : MeasurementAsErasure.pinch id darkState =
      ((1 / 2 : ℂ) • darkState + (1 / 2 : ℂ) • brightState) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [MeasurementAsErasure.pinch_apply, darkState, brightState, darkVec, brightVec] <;>
      ring
  have horth : brightState * darkState = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [brightState, darkState, brightVec, darkVec, Matrix.mul_apply, Matrix.of_apply,
        Fin.sum_univ_three]
  have hbright_tr : (brightState * brightState).trace = 1 := by
    have hbsq : brightState * brightState = brightState := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [brightState, brightVec, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_three] <;>
        · field_simp [h2ne]; ring_nf; rw [h2]
    rw [hbsq]
    have hhalf : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (1 / 2 : ℂ) := by
      field_simp [h2ne]
      exact h2.symm
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_three, brightState, brightVec, Matrix.of_apply]
    simp [hhalf]
    norm_num
  refine ⟨hpinch, ?_, ?_⟩
  · have hhalf : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (1 / 2 : ℂ) := by
      field_simp [h2ne]
      exact h2.symm
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_three, Matrix.mul_apply,
      MeasurementAsErasure.pinch_apply, darkState, darkVec, Matrix.of_apply]
    simp [hhalf]
    norm_num
  · unfold hakenStroblDeph
    rw [hpinch, Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_sub, Matrix.mul_add,
      Matrix.mul_smul, Matrix.mul_smul, horth, smul_zero, zero_add, sub_zero,
      Matrix.trace_smul, hbright_tr]
    simp [Complex.ofReal_div]
    ring

/-- Denominator coefficients `(A, B, C)` of the exact integrated 3-site Haken–Strobl Lindblad
transfer efficiency starting in the dark state `|ψ_-⟩`, with coherent coupling `J`, trap rate `κ`,
and uniform loss rate `Γ`. -/
def threeSiteA (J κ Γ : ℝ) : ℝ :=
  Γ * (κ + Γ) + Γ ^ 2 * (1 + (κ + Γ) * (κ / 2 + Γ) / (4 * J ^ 2))

def threeSiteB (J κ Γ : ℝ) : ℝ :=
  (κ + Γ) / 2 + Γ * (1 + (κ + Γ) * (κ / 2 + 2 * Γ) / (4 * J ^ 2))

def threeSiteC (J κ Γ : ℝ) : ℝ :=
  Γ * (κ + Γ) / (4 * J ^ 2)

/-- Exact integrated trap transfer efficiency `η(γ) = κ ∫₀^∞ ρ₂₂(t) dt` of the 3-site Λ-network
starting in the dark state `|ψ_-⟩`, under Haken–Strobl dephasing `γ`, trapping `κ`, and loss `Γ`. -/
def threeSiteEfficiency (J κ Γ γ : ℝ) : ℝ :=
  rationalTurnover (κ / 2) (threeSiteA J κ Γ) (threeSiteB J κ Γ) (threeSiteC J κ Γ) γ

/-- Optimal dephasing rate `γ* = √(A / C)` maximising the 3-site dark-state transfer efficiency. -/
def threeSiteOptGamma (J κ Γ : ℝ) : ℝ :=
  rationalTurnoverOpt (threeSiteA J κ Γ) (threeSiteC J κ Γ)

theorem threeSiteA_pos {J κ Γ : ℝ} (hJ : J ≠ 0) (hκ : 0 < κ) (hΓ : 0 < Γ) :
    0 < threeSiteA J κ Γ := by
  unfold threeSiteA
  have h1 : 0 < Γ * (κ + Γ) := by positivity
  have h2 : 0 ≤ Γ ^ 2 * (1 + (κ + Γ) * (κ / 2 + Γ) / (4 * J ^ 2)) := by
    have hJ2 : 0 < 4 * J ^ 2 := by positivity
    have : 0 ≤ (κ + Γ) * (κ / 2 + Γ) / (4 * J ^ 2) := div_nonneg (by positivity) hJ2.le
    positivity
  linarith

theorem threeSiteB_pos {J κ Γ : ℝ} (hJ : J ≠ 0) (hκ : 0 < κ) (hΓ : 0 < Γ) :
    0 < threeSiteB J κ Γ := by
  unfold threeSiteB
  have h1 : 0 < (κ + Γ) / 2 := by positivity
  have h2 : 0 ≤ Γ * (1 + (κ + Γ) * (κ / 2 + 2 * Γ) / (4 * J ^ 2)) := by
    have hJ2 : 0 < 4 * J ^ 2 := by positivity
    have : 0 ≤ (κ + Γ) * (κ / 2 + 2 * Γ) / (4 * J ^ 2) := div_nonneg (by positivity) hJ2.le
    positivity
  linarith

theorem threeSiteC_pos {J κ Γ : ℝ} (hJ : J ≠ 0) (hκ : 0 < κ) (hΓ : 0 < Γ) :
    0 < threeSiteC J κ Γ := by
  unfold threeSiteC
  have hJ2 : 0 < 4 * J ^ 2 := by positivity
  exact div_pos (by positivity) hJ2

/-- **Exact integrated Lindblad population balance for the 3-site Λ-network:**
the integrated populations `(P_-, P_+, P_2)` with bright-to-trap effective hopping rate
`R(γ) = 4 J^2 / (γ + κ/2 + Γ)` satisfy all three integrated master-equation balance laws:
1. Dark-state balance: `(γ/2 + Γ) P_- - (γ/2) P_+ = 1` (initial population `1` in `|ψ_-⟩`),
2. Bright-state balance: `(γ/2) (P_- - P_+) - R(γ) (P_+ - P_2) - Γ P_+ = 0`,
3. Trap-state balance: `R(γ) (P_+ - P_2) - (κ + Γ) P_2 = 0`,
and the resulting trap yield `κ * P_2` equals `threeSiteEfficiency J κ Γ γ` identically! -/
theorem threeSiteEfficiency_solves_integrated_lindblad
    {J κ Γ γ : ℝ} (hJ : J ≠ 0) (hκ : 0 < κ) (hΓ : 0 < Γ) (hγ : 0 ≤ γ) :
    let R := 4 * J ^ 2 / (γ + κ / 2 + Γ)
    let P2 := threeSiteEfficiency J κ Γ γ / κ
    let Pp := (1 + (κ + Γ) / R) * P2
    let Pm := (1 + (γ / 2) * Pp) / (γ / 2 + Γ)
    ((γ / 2 + Γ) * Pm - (γ / 2) * Pp = 1) ∧
    ((γ / 2) * (Pm - Pp) - R * (Pp - P2) - Γ * Pp = 0) ∧
    (R * (Pp - P2) - (κ + Γ) * P2 = 0) ∧
    (κ * P2 = threeSiteEfficiency J κ Γ γ) := by
  dsimp only
  have hJ2 : (4 * J ^ 2 : ℝ) ≠ 0 := by positivity
  have hdenomR : 0 < γ + κ / 2 + Γ := by linarith
  have hRpos : 0 < 4 * J ^ 2 / (γ + κ / 2 + Γ) := div_pos (by positivity) hdenomR
  have hγΓ : 0 < γ / 2 + Γ := by linarith
  have hA := threeSiteA_pos hJ hκ hΓ
  have hB := threeSiteB_pos hJ hκ hΓ
  have hC := threeSiteC_pos hJ hκ hΓ
  have hDpos : 0 < threeSiteA J κ Γ + threeSiteB J κ Γ * γ + threeSiteC J κ Γ * γ ^ 2 :=
    rationalTurnover_denom_pos hA hB.le hC hγ
  have hD_eq :
      threeSiteA J κ Γ + threeSiteB J κ Γ * γ + threeSiteC J κ Γ * γ ^ 2 =
        (γ / 2 + Γ) * (κ + Γ) +
          Γ * (γ + Γ) * (1 + (κ + Γ) * (γ + κ / 2 + Γ) / (4 * J ^ 2)) := by
    unfold threeSiteA threeSiteB threeSiteC
    field_simp [hJ2]
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · field_simp [hγΓ.ne']
    ring
  · have hP2_eq :
        threeSiteEfficiency J κ Γ γ / κ =
          (γ / 2) / (threeSiteA J κ Γ + threeSiteB J κ Γ * γ + threeSiteC J κ Γ * γ ^ 2) := by
      unfold threeSiteEfficiency rationalTurnover
      field_simp [hκ.ne', hDpos.ne']
    rw [hP2_eq]
    field_simp [hγΓ.ne', hRpos.ne', hDpos.ne', hJ2, hdenomR.ne']
    unfold threeSiteA threeSiteB threeSiteC
    field_simp [hJ2]
    ring
  · field_simp [hRpos.ne']
    ring
  · exact mul_div_cancel₀ _ hκ.ne'

/-- **Main ENAQT theorem for the 3-site Λ-network:**
starting in the dark state `|ψ_-⟩`, the exact integrated transfer efficiency satisfies:
- `η(0) = 0` (coherent destructive interference in the ring regime `ℂ`),
- `0 < η(γ) < 1` for every `γ > 0` (partial registration unlocks transport),
- unique strict global maximum at `γ* = threeSiteOptGamma J κ Γ > 0`,
- strictly increasing on `[0, γ*]` and strictly decreasing on `[γ*, ∞)`,
- `η(γ) → 0` as `γ → ∞` with Zeno rate `γ * η(γ) → 2 J^2 κ / (Γ (κ + Γ))`. -/
theorem threeSiteEfficiency_turnover {J κ Γ : ℝ} (hJ : J ≠ 0) (hκ : 0 < κ) (hΓ : 0 < Γ) :
    threeSiteEfficiency J κ Γ 0 = 0 ∧
      0 < threeSiteOptGamma J κ Γ ∧
      0 < threeSiteEfficiency J κ Γ (threeSiteOptGamma J κ Γ) ∧
      (∀ γ, 0 < γ → threeSiteEfficiency J κ Γ γ < 1) ∧
      (∀ γ, 0 ≤ γ → γ ≠ threeSiteOptGamma J κ Γ →
        threeSiteEfficiency J κ Γ γ < threeSiteEfficiency J κ Γ (threeSiteOptGamma J κ Γ)) ∧
      StrictMonoOn (threeSiteEfficiency J κ Γ) (Icc 0 (threeSiteOptGamma J κ Γ)) ∧
      StrictAntiOn (threeSiteEfficiency J κ Γ) (Ici (threeSiteOptGamma J κ Γ)) ∧
      Tendsto (threeSiteEfficiency J κ Γ) atTop (nhds 0) ∧
      Tendsto (fun γ => γ * threeSiteEfficiency J κ Γ γ) atTop
        (nhds (2 * J ^ 2 * κ / (Γ * (κ + Γ)))) := by
  have hα : 0 < κ / 2 := by positivity
  have hA := threeSiteA_pos hJ hκ hΓ
  have hB := threeSiteB_pos hJ hκ hΓ
  have hC := threeSiteC_pos hJ hκ hΓ
  refine ⟨rationalTurnover_zero _ _ _ _,
    rationalTurnoverOpt_pos hA hC,
    rationalTurnover_pos hα hA hB.le hC (rationalTurnoverOpt_pos hA hC),
    ?_, ?_,
    rationalTurnover_strictMonoOn_below hα hA hB.le hC,
    rationalTurnover_strictAntiOn_above hα hA hB.le hC,
    rationalTurnover_tendsto_atTop_zero hC, ?_⟩
  · intro γ hγ
    unfold threeSiteEfficiency rationalTurnover
    have hden := rationalTurnover_denom_pos hA hB.le hC hγ.le
    rw [div_lt_one hden]
    have hBgt : κ / 2 < threeSiteB J κ Γ := by
      unfold threeSiteB
      have hJ2 : 0 < 4 * J ^ 2 := by positivity
      have hterm : 0 ≤ Γ * (1 + (κ + Γ) * (κ / 2 + 2 * Γ) / (4 * J ^ 2)) := by
        have : 0 ≤ (κ + Γ) * (κ / 2 + 2 * Γ) / (4 * J ^ 2) := div_nonneg (by positivity) hJ2.le
        positivity
      linarith
    have hCnn : 0 ≤ threeSiteC J κ Γ * γ ^ 2 := mul_nonneg hC.le (sq_nonneg γ)
    nlinarith
  · intro γ hγ hne
    exact rationalTurnover_lt_opt_of_ne hα hA hB.le hC hγ hne
  · have hlim := rationalTurnover_tendsto_high_asymptote (α := κ / 2) (A := threeSiteA J κ Γ)
      (B := threeSiteB J κ Γ) hC
    have hval : (κ / 2) / threeSiteC J κ Γ = 2 * J ^ 2 * κ / (Γ * (κ + Γ)) := by
      unfold threeSiteC
      have hJ2 : (4 * J ^ 2 : ℝ) ≠ 0 := by positivity
      have hΓκ : Γ * (κ + Γ) ≠ 0 := by positivity
      field_simp [hJ2, hΓκ]
      ring
    rwa [hval] at hlim

/-- **Ring vs. Zero-Sum-Free ENAQT link (`Unification.Dequantization` + `MeasurementAsErasure`):**
at `γ = 0` complex amplitudes cancel (`¬ ZeroSumFree ℂ`, trapping `darkState` with `η(0) = 0`),
while site-pinching lands in classical nonnegative populations (`ZeroSumFree ℝ≥0`, where
cancellation is impossible), and intermediate dephasing strictly outperforms both extremes. -/
theorem enaqt_dequantization_bridge {J κ Γ : ℝ} (hJ : J ≠ 0) (hκ : 0 < κ) (hΓ : 0 < Γ) :
    (¬ Dequantization.ZeroSumFree ℂ) ∧
      Dequantization.ZeroSumFree ℝ≥0 ∧
      threeSiteHam J *ᵥ darkVec = 0 ∧
      threeSiteEfficiency J κ Γ 0 = 0 ∧
      0 < threeSiteEfficiency J κ Γ (threeSiteOptGamma J κ Γ) ∧
      Tendsto (threeSiteEfficiency J κ Γ) atTop (nhds 0) :=
  ⟨Dequantization.not_zeroSumFree_complex,
   Dequantization.zeroSumFree_nnreal,
   threeSiteHam_mulVec_darkVec J,
   (threeSiteEfficiency_turnover hJ hκ hΓ).1,
   (threeSiteEfficiency_turnover hJ hκ hΓ).2.2.1,
   (threeSiteEfficiency_turnover hJ hκ hΓ).2.2.2.2.2.2.2.1⟩

/-- **Radical-pair Haberkorn triplet product yield** (Part A §5; Haberkorn 1976; Kominis 2009;
Jones & Hore 2010) for a two-level `|S⟩ ↔ |T₀⟩` pair with coherent mixing frequency `ω`, singlet
recombination rate `k_S`, and triplet escape rate `k_T`, starting in the pure singlet `|S⟩`:
`Φ_T(k_S) = 4 ω^2 k_T / (k_S k_T (k_S + k_T) + 4 ω^2 (k_S + k_T))`. -/
def radicalPairTripletYield (ω kT kS : ℝ) : ℝ :=
  4 * ω ^ 2 * kT / (kS * kT * (kS + kT) + 4 * ω ^ 2 * (kS + kT))

/-- **Quantum Zeno suppression in radical pairs:** for fixed coherent spin mixing `ω ≠ 0` and
triplet escape `k_T > 0`, rapid spin-selective singlet recombination (`k_S → ∞`) freezes the
radical pair in the singlet state and drives the triplet product yield `Φ_T(k_S) → 0`
as `4 ω^2 / k_S^2`. -/
theorem radicalPair_zeno_suppression {ω kT : ℝ} (hω : ω ≠ 0) (hkT : 0 < kT) :
    (∀ kS, 0 < kS → 0 < radicalPairTripletYield ω kT kS ∧ radicalPairTripletYield ω kT kS < 1) ∧
      Tendsto (fun kS => kS ^ 2 * radicalPairTripletYield ω kT kS) atTop (nhds (4 * ω ^ 2)) ∧
      Tendsto (radicalPairTripletYield ω kT) atTop (nhds 0) := by
  have hω2 : 0 < 4 * ω ^ 2 := by positivity
  have hbounds : ∀ kS, 0 < kS →
      0 < radicalPairTripletYield ω kT kS ∧ radicalPairTripletYield ω kT kS < 1 := by
    intro kS hkS
    unfold radicalPairTripletYield
    have hden : 0 < kS * kT * (kS + kT) + 4 * ω ^ 2 * (kS + kT) := by positivity
    constructor
    · exact div_pos (by positivity) hden
    · rw [div_lt_one hden]
      nlinarith [mul_pos (mul_pos hkS hkT) (add_pos hkS hkT), mul_pos hω2 hkS]
  have hasymp : Tendsto (fun kS => kS ^ 2 * radicalPairTripletYield ω kT kS) atTop
      (nhds (4 * ω ^ 2)) := by
    have heq :
        (fun kS => kS ^ 2 * radicalPairTripletYield ω kT kS) =ᶠ[atTop]
          (fun kS => (4 * ω ^ 2 * kT) / (kT * (1 + kT * kS⁻¹) + 4 * ω ^ 2 * (kS⁻¹ + kT * (kS⁻¹) ^ 2))) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with kS hkS
      unfold radicalPairTripletYield
      field_simp [hkS.ne']
    rw [tendsto_congr' heq]
    have hinv : Tendsto (fun kS : ℝ => kS⁻¹) atTop (nhds (0 : ℝ)) := tendsto_inv_atTop_zero
    have hden : Tendsto
        (fun kS : ℝ => kT * (1 + kT * kS⁻¹) + 4 * ω ^ 2 * (kS⁻¹ + kT * (kS⁻¹) ^ 2))
        atTop (nhds kT) := by
      have h1 : Tendsto (fun kS : ℝ => kT * (1 + kT * kS⁻¹)) atTop (nhds (kT * (1 + kT * 0))) :=
        tendsto_const_nhds.mul (tendsto_const_nhds.add (tendsto_const_nhds.mul hinv))
      have h2 : Tendsto (fun kS : ℝ => 4 * ω ^ 2 * (kS⁻¹ + kT * (kS⁻¹) ^ 2)) atTop
          (nhds (4 * ω ^ 2 * (0 + kT * 0 ^ 2))) :=
        tendsto_const_nhds.mul (hinv.add (tendsto_const_nhds.mul (hinv.pow 2)))
      simpa using h1.add h2
    have hdiv := (tendsto_const_nhds (x := 4 * ω ^ 2 * kT)).div hden hkT.ne'
    simpa only [Pi.div_def, mul_div_cancel_right₀ _ hkT.ne'] using hdiv
  have hzero : Tendsto (radicalPairTripletYield ω kT) atTop (nhds 0) := by
    have heq :
        radicalPairTripletYield ω kT =ᶠ[atTop]
          (fun kS => (kS⁻¹) ^ 2 * (kS ^ 2 * radicalPairTripletYield ω kT kS)) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with kS hkS
      field_simp [hkS.ne']
    rw [tendsto_congr' heq]
    simpa using (tendsto_inv_atTop_zero.pow 2).mul hasymp
  exact ⟨hbounds, hasymp, hzero⟩

end ENAQT

/-! ## Section 3: Part (b) — Kramers Rate Theory and the Kramers Turnover

Formalises Kramers's escape-rate theory (Kramers 1940;
Pollak–Grabert–Hänggi 1989; Hänggi–Talkner–Borkovec 1990; Rondin et al. 2017):
- Transition-state-theory ceiling `kTST ω₀ E_b kT = (ω₀ / 2π) exp(-E_b / kT)`,
- Exact moderate-to-high friction spatial-diffusion transmission factor `kramersSD ω_b γ` with
  Smoluchowski asymptote `~ ω_b / γ`,
- Solvable turnover interpolation `kramersTurnover k_tst c_ed c_sd γ` matching both energy-diffusion
  (`~ k_tst c_ed γ`) and spatial-diffusion (`~ k_tst c_sd / γ`) limits, strictly below `k_tst`,
  with unique strict interior maximum at `γ* = √(c_sd / c_ed)`,
- Threshold-registration link (`ThresholdRecord.threshold`).
-/

section KramersTurnover

/-- Transition-State-Theory (TST) barrier-crossing ceiling
`k_TST = (ω₀ / 2π) exp(-E_b / kT)`. -/
def kTST (ω₀ E_b kT : ℝ) : ℝ :=
  (ω₀ / (2 * Real.pi)) * Real.exp (-E_b / kT)

/-- `kTST` is strictly positive whenever `ω₀ > 0`. -/
theorem kTST_pos {ω₀ E_b kT : ℝ} (hω₀ : 0 < ω₀) : 0 < kTST ω₀ E_b kT :=
  mul_pos (div_pos hω₀ (by positivity)) (Real.exp_pos _)

/-- Exact Kramers moderate-to-high friction (spatial-diffusion) transmission factor (Kramers 1940):
`κ_SD(γ) = (√((γ/2)^2 + ω_b^2) - γ/2) / ω_b`. -/
def kramersSD (ω_b γ : ℝ) : ℝ :=
  (Real.sqrt ((γ / 2) ^ 2 + ω_b ^ 2) - γ / 2) / ω_b

/-- Rationalized form: `κ_SD(γ) = ω_b / (√((γ/2)^2 + ω_b^2) + γ/2)`. -/
theorem kramersSD_eq_div {ω_b : ℝ} (hω : 0 < ω_b) (γ : ℝ) :
    kramersSD ω_b γ = ω_b / (Real.sqrt ((γ / 2) ^ 2 + ω_b ^ 2) + γ / 2) := by
  have hsq_pos : 0 < (γ / 2) ^ 2 + ω_b ^ 2 := by positivity
  have hrt : (Real.sqrt ((γ / 2) ^ 2 + ω_b ^ 2)) ^ 2 = (γ / 2) ^ 2 + ω_b ^ 2 :=
    Real.sq_sqrt hsq_pos.le
  have hgt : |γ / 2| < Real.sqrt ((γ / 2) ^ 2 + ω_b ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith [sq_pos_of_pos hω])
  have hsum_pos : 0 < Real.sqrt ((γ / 2) ^ 2 + ω_b ^ 2) + γ / 2 := by
    linarith [neg_abs_le (γ / 2)]
  unfold kramersSD
  rw [div_eq_div_iff hω.ne' hsum_pos.ne']
  linear_combination hrt

/-- For `ω_b > 0` and `γ > 0`, `0 < κ_SD(γ) < 1` (friction strictly depresses rate below TST). -/
theorem kramersSD_bounds {ω_b γ : ℝ} (hω : 0 < ω_b) (hγ : 0 < γ) :
    0 < kramersSD ω_b γ ∧ kramersSD ω_b γ < 1 := by
  rw [kramersSD_eq_div hω]
  have hlt_sq : ω_b ^ 2 < (γ / 2) ^ 2 + ω_b ^ 2 := by
    linarith [sq_pos_of_pos (half_pos hγ)]
  have hrt_gt : ω_b < Real.sqrt ((γ / 2) ^ 2 + ω_b ^ 2) := by
    calc
      ω_b = Real.sqrt (ω_b ^ 2) := (Real.sqrt_sq hω.le).symm
      _ < Real.sqrt ((γ / 2) ^ 2 + ω_b ^ 2) := Real.sqrt_lt_sqrt (sq_nonneg _) hlt_sq
  have hden : ω_b < Real.sqrt ((γ / 2) ^ 2 + ω_b ^ 2) + γ / 2 := by linarith
  exact ⟨div_pos hω (lt_trans hω hden), (div_lt_one (lt_trans hω hden)).mpr hden⟩

/-- **Smoluchowski (high-friction) asymptote of Kramers's exact spatial-diffusion factor:**
`γ * κ_SD(γ) → ω_b` as `γ → ∞` (so `k_SD(γ) ~ (ω_b / γ) k_TST`). -/
theorem kramersSD_smoluchowski_asymptote {ω_b : ℝ} (hω : 0 < ω_b) :
    Tendsto (fun γ => γ * kramersSD ω_b γ) atTop (nhds ω_b) := by
  have heq :
      (fun γ => γ * kramersSD ω_b γ) =ᶠ[atTop]
        (fun γ => ω_b / (Real.sqrt (1 / 4 + ω_b ^ 2 * (γ⁻¹) ^ 2) + 1 / 2)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with γ hγ
    rw [kramersSD_eq_div hω]
    have hsqrt : Real.sqrt ((γ / 2) ^ 2 + ω_b ^ 2) =
        γ * Real.sqrt (1 / 4 + ω_b ^ 2 * (γ⁻¹) ^ 2) := by
      have harg : (γ / 2) ^ 2 + ω_b ^ 2 = γ ^ 2 * (1 / 4 + ω_b ^ 2 * (γ⁻¹) ^ 2) := by
        field_simp [hγ.ne']
        ring
      rw [harg, Real.sqrt_mul (sq_nonneg γ), Real.sqrt_sq hγ.le]
    rw [hsqrt]
    have hden_pos : 0 < Real.sqrt (1 / 4 + ω_b ^ 2 * (γ⁻¹) ^ 2) + 1 / 2 := by positivity
    have hden_eq :
        γ * Real.sqrt (1 / 4 + ω_b ^ 2 * (γ⁻¹) ^ 2) + γ / 2 =
          γ * (Real.sqrt (1 / 4 + ω_b ^ 2 * (γ⁻¹) ^ 2) + 1 / 2) := by ring
    rw [hden_eq]
    field_simp [hγ.ne', hden_pos.ne']
  rw [tendsto_congr' heq]
  have hinv : Tendsto (fun γ : ℝ => γ⁻¹) atTop (nhds (0 : ℝ)) := tendsto_inv_atTop_zero
  have harg : Tendsto (fun γ : ℝ => 1 / 4 + ω_b ^ 2 * (γ⁻¹) ^ 2) atTop (nhds (1 / 4 : ℝ)) := by
    have h2 : Tendsto (fun γ : ℝ => ω_b ^ 2 * (γ⁻¹) ^ 2) atTop (nhds (ω_b ^ 2 * 0 ^ 2)) :=
      tendsto_const_nhds.mul (hinv.pow 2)
    simpa using tendsto_const_nhds.add h2
  have hrt : Tendsto (fun γ : ℝ => Real.sqrt (1 / 4 + ω_b ^ 2 * (γ⁻¹) ^ 2)) atTop (nhds (1 / 2 : ℝ)) := by
    have h14 : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [← h14]
    exact harg.sqrt
  have hden : Tendsto (fun γ : ℝ => Real.sqrt (1 / 4 + ω_b ^ 2 * (γ⁻¹) ^ 2) + 1 / 2)
      atTop (nhds (1 : ℝ)) := by
    have hsum := hrt.add (tendsto_const_nhds (x := (1 / 2 : ℝ)))
    rwa [show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num] at hsum
  have hdiv := (tendsto_const_nhds (x := ω_b)).div hden one_ne_zero
  simpa only [Pi.div_def, div_one] using hdiv

/-- **Solvable Kramers turnover interpolation** bridging low-friction energy diffusion
(`k_ED(γ) = k_tst * c_ed * γ`, where `c_ed = I(E_b) / kT`) and high-friction spatial diffusion
(`k_SD(γ) = k_tst * c_sd / γ`, where `c_sd = ω_b`), capped strictly below the TST ceiling `k_tst`:
`k(γ) = (1 / (k_tst c_ed γ) + 1 / k_tst + γ / (k_tst c_sd))⁻¹
      = k_tst c_ed c_sd γ / (c_sd + c_ed c_sd γ + c_ed γ^2)`. -/
def kramersTurnover (k_tst c_ed c_sd γ : ℝ) : ℝ :=
  rationalTurnover (k_tst * c_ed * c_sd) c_sd (c_ed * c_sd) c_ed γ

/-- Optimal Kramers turnover friction `γ* = √(c_sd / c_ed)`. -/
def kramersOptFriction (c_ed c_sd : ℝ) : ℝ :=
  rationalTurnoverOpt c_sd c_ed

/-- **Main Kramers turnover theorem:**
for `k_tst, c_ed, c_sd > 0`:
1. `k(0) = 0` (zero bath coupling $\implies$ zero barrier escape),
2. **Low-friction (energy-diffusion) asymptote:** `k(γ) / γ → k_tst * c_ed` as `γ → 0+`,
3. **High-friction (spatial-diffusion) asymptote:** `γ * k(γ) → k_tst * c_sd` as `γ → ∞`,
4. **TST ceiling:** `0 < k(γ) < k_tst` for every `γ > 0`,
5. **Interior turnover maximum:** unique strict global maximum at `γ* = √(c_sd / c_ed)` with
   explicit peak `k_tst * √(c_ed c_sd) / (2 + √(c_ed c_sd))`, strictly increasing on `[0, γ*]` and
   strictly decreasing on `[γ*, ∞)`, decaying to `0` as `γ → ∞`. -/
theorem kramersTurnover_properties {k_tst c_ed c_sd : ℝ}
    (hk : 0 < k_tst) (hed : 0 < c_ed) (hsd : 0 < c_sd) :
    kramersTurnover k_tst c_ed c_sd 0 = 0 ∧
      Tendsto (fun γ => kramersTurnover k_tst c_ed c_sd γ / γ) (nhdsWithin 0 (Ioi 0))
        (nhds (k_tst * c_ed)) ∧
      Tendsto (fun γ => γ * kramersTurnover k_tst c_ed c_sd γ) atTop (nhds (k_tst * c_sd)) ∧
      (∀ γ, 0 < γ → 0 < kramersTurnover k_tst c_ed c_sd γ ∧
        kramersTurnover k_tst c_ed c_sd γ < k_tst) ∧
      0 < kramersOptFriction c_ed c_sd ∧
      (∀ γ, 0 ≤ γ → γ ≠ kramersOptFriction c_ed c_sd →
        kramersTurnover k_tst c_ed c_sd γ <
          kramersTurnover k_tst c_ed c_sd (kramersOptFriction c_ed c_sd)) ∧
      StrictMonoOn (kramersTurnover k_tst c_ed c_sd) (Icc 0 (kramersOptFriction c_ed c_sd)) ∧
      StrictAntiOn (kramersTurnover k_tst c_ed c_sd) (Ici (kramersOptFriction c_ed c_sd)) ∧
      Tendsto (kramersTurnover k_tst c_ed c_sd) atTop (nhds 0) := by
  have hα : 0 < k_tst * c_ed * c_sd := by positivity
  have hB : 0 ≤ c_ed * c_sd := by positivity
  refine ⟨rationalTurnover_zero _ _ _ _, ?_, ?_, ?_,
    rationalTurnoverOpt_pos hsd hed,
    fun γ hγ hne => rationalTurnover_lt_opt_of_ne hα hsd hB hed hγ hne,
    rationalTurnover_strictMonoOn_below hα hsd hB hed,
    rationalTurnover_strictAntiOn_above hα hsd hB hed,
    rationalTurnover_tendsto_atTop_zero hed⟩
  · have h := rationalTurnover_tendsto_low_slope (α := k_tst * c_ed * c_sd) (B := c_ed * c_sd)
      (C := c_ed) hsd
    have hval : k_tst * c_ed * c_sd / c_sd = k_tst * c_ed := mul_div_cancel_right₀ _ hsd.ne'
    rwa [hval] at h
  · have h := rationalTurnover_tendsto_high_asymptote (α := k_tst * c_ed * c_sd) (A := c_sd)
      (B := c_ed * c_sd) hed
    have hval : k_tst * c_ed * c_sd / c_ed = k_tst * c_sd := by field_simp [hed.ne']
    rwa [hval] at h
  · intro γ hγ
    refine ⟨rationalTurnover_pos hα hsd hB hed hγ, ?_⟩
    unfold kramersTurnover rationalTurnover
    have hden := rationalTurnover_denom_pos hsd hB hed hγ.le
    rw [div_lt_iff₀ hden]
    have hpos : 0 < k_tst * (c_sd + c_ed * γ ^ 2) := by positivity
    nlinarith

/-- **Reaction = threshold crossing = registration (`Unification.ThresholdRecord`):**
a trajectory with reaction-coordinate energy `E` registers as a barrier crossing at threshold `E_b`
iff `ThresholdRecord.threshold E_b E = true` (`E_b ≤ E`). -/
theorem kramers_reaction_is_threshold_registration (E_b E : ℝ) :
    ThresholdRecord.threshold E_b E = true ↔ E_b ≤ E :=
  ThresholdRecord.threshold_fires E_b E

end KramersTurnover

/-! ## Section 4: Part (c) — Marcus Electron-Transfer Theory and the Inverted Region

Formalises the semi-classical Marcus rate (Marcus 1956,
1964; Miller, Calcaterra & Closs 1984):
`k(ΔG°) = A * exp(-(ΔG° + λ)^2 / (4 λ k_B T))`,
proving global optimality at `ΔG° = -λ`, strict monotonicity in both the normal (`ΔG° > -λ`) and
inverted (`ΔG° < -λ`) regions, two-sided decay to `0`, and the complementary bath-coupling optimum
as a function of reorganisation energy `λ`.
-/

section MarcusTheory

/-- Semi-classical non-adiabatic Marcus electron-transfer rate:
`k(dG) = A * exp(-(dG + lam)^2 / (4 * lam * kT))`. -/
def marcusRate (A lam kT dG : ℝ) : ℝ :=
  A * Real.exp (-((dG + lam) ^ 2) / (4 * lam * kT))

/-- The Marcus rate is always strictly positive for `A > 0`. -/
theorem marcusRate_pos {A lam kT : ℝ} (hA : 0 < A) (dG : ℝ) :
    0 < marcusRate A lam kT dG :=
  mul_pos hA (Real.exp_pos _)

/-- Activationless peak at `ΔG° = -λ`: `k(-λ) = A`. -/
theorem marcusRate_at_neg_lam (A lam kT : ℝ) :
    marcusRate A lam kT (-lam) = A := by
  simp [marcusRate]

/-- Global maximum: `k(ΔG°) ≤ k(-λ) = A` for all `ΔG° ∈ ℝ` (when `A, λ, kT > 0`). -/
theorem marcusRate_le_peak {A lam kT : ℝ} (hA : 0 < A) (hlam : 0 < lam) (hkT : 0 < kT) (dG : ℝ) :
    marcusRate A lam kT dG ≤ marcusRate A lam kT (-lam) := by
  rw [marcusRate_at_neg_lam]
  unfold marcusRate
  have hden : 0 < 4 * lam * kT := by positivity
  have hexp : -((dG + lam) ^ 2) / (4 * lam * kT) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) hden.le
  calc
    A * Real.exp (-((dG + lam) ^ 2) / (4 * lam * kT)) ≤ A * Real.exp 0 :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) hA.le
    _ = A := by simp

/-- Strict uniqueness of the activationless maximum: `dG ≠ -lam → k(dG) < k(-lam)`. -/
theorem marcusRate_lt_peak_of_ne {A lam kT : ℝ}
    (hA : 0 < A) (hlam : 0 < lam) (hkT : 0 < kT) {dG : ℝ} (hne : dG ≠ -lam) :
    marcusRate A lam kT dG < marcusRate A lam kT (-lam) := by
  rw [marcusRate_at_neg_lam]
  unfold marcusRate
  have hden : 0 < 4 * lam * kT := by positivity
  have hsum : dG + lam ≠ 0 := by intro h; exact hne (eq_neg_of_add_eq_zero_left h)
  have hexp : -((dG + lam) ^ 2) / (4 * lam * kT) < 0 :=
    div_neg_of_neg_of_pos (neg_lt_zero.mpr (sq_pos_of_ne_zero hsum)) hden
  calc
    A * Real.exp (-((dG + lam) ^ 2) / (4 * lam * kT)) < A * Real.exp 0 :=
      mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr hexp) hA
    _ = A := by simp

/-- **Normal region (`dG ≥ -lam`):** `k(dG)` is strictly decreasing in `dG` (i.e., strictly
increasing with exergonic driving force `-dG` up to `λ`). -/
theorem marcusRate_normal_region_strictAntiOn {A lam kT : ℝ}
    (hA : 0 < A) (hlam : 0 < lam) (hkT : 0 < kT) :
    StrictAntiOn (marcusRate A lam kT) (Ici (-lam)) := by
  intro dG₁ h1 dG₂ h2 hlt
  unfold marcusRate
  have hden : 0 < 4 * lam * kT := by positivity
  have hnn1 : 0 ≤ dG₁ + lam := by linarith [Set.mem_Ici.mp h1]
  have hlt_sum : dG₁ + lam < dG₂ + lam := by linarith
  have hsq : (dG₁ + lam) ^ 2 < (dG₂ + lam) ^ 2 := by nlinarith
  have hexp : -((dG₂ + lam) ^ 2) / (4 * lam * kT) < -((dG₁ + lam) ^ 2) / (4 * lam * kT) :=
    div_lt_div_of_pos_right (neg_lt_neg hsq) hden
  exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr hexp) hA

/-- **Marcus Inverted Region (`dG ≤ -lam`):** `k(dG)` is strictly *increasing* in `dG`, meaning that
making the reaction *more* exergonic (`dG₁ < dG₂ ≤ -lam`, i.e., `-dG₁ > -dG₂ ≥ λ`) **strictly
decreases** the electron-transfer rate (`k(dG₁) < k(dG₂)`). -/
theorem marcusRate_inverted_region_strictMonoOn {A lam kT : ℝ}
    (hA : 0 < A) (hlam : 0 < lam) (hkT : 0 < kT) :
    StrictMonoOn (marcusRate A lam kT) (Iic (-lam)) := by
  intro dG₁ h1 dG₂ h2 hlt
  unfold marcusRate
  have hden : 0 < 4 * lam * kT := by positivity
  have hnp2 : dG₂ + lam ≤ 0 := by linarith [Set.mem_Iic.mp h2]
  have hlt_sum : dG₁ + lam < dG₂ + lam := by linarith
  have hsq : (dG₂ + lam) ^ 2 < (dG₁ + lam) ^ 2 := by nlinarith
  have hexp : -((dG₁ + lam) ^ 2) / (4 * lam * kT) < -((dG₂ + lam) ^ 2) / (4 * lam * kT) :=
    div_lt_div_of_pos_right (neg_lt_neg hsq) hden
  exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr hexp) hA

/-- Two-sided decay of the Marcus rate as `ΔG° → +∞` (deep normal / endergonic) and
`ΔG° → -∞` (deep inverted region). -/
theorem marcusRate_tendsto_zero_both_ends {A lam kT : ℝ}
    (hlam : 0 < lam) (hkT : 0 < kT) :
    Tendsto (marcusRate A lam kT) atTop (nhds 0) ∧
      Tendsto (marcusRate A lam kT) atBot (nhds 0) := by
  have hden : 0 < 4 * lam * kT := by positivity
  have htop_sq : Tendsto (fun dG : ℝ => (dG + lam) ^ 2) atTop atTop := by
    have hadd : Tendsto (fun dG : ℝ => dG + lam) atTop atTop :=
      tendsto_atTop_add_const_right atTop lam tendsto_id
    exact (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hadd
  have hbot_sq : Tendsto (fun dG : ℝ => (dG + lam) ^ 2) atBot atTop := by
    have hadd : Tendsto (fun dG : ℝ => -(dG + lam)) atBot atTop := by
      have h1 : Tendsto (fun dG : ℝ => dG + lam) atBot atBot :=
        tendsto_atBot_add_const_right atBot lam tendsto_id
      exact tendsto_neg_atBot_atTop.comp h1
    have hcomp := (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hadd
    simpa only [Function.comp_def, neg_sq] using hcomp
  have hexp_of : ∀ {l : Filter ℝ},
      Tendsto (fun dG : ℝ => (dG + lam) ^ 2) l atTop →
      Tendsto (marcusRate A lam kT) l (nhds 0) := by
    intro l hsq
    have hdiv : Tendsto (fun dG : ℝ => (dG + lam) ^ 2 / (4 * lam * kT)) l atTop :=
      hsq.atTop_div_const hden
    have hneg : Tendsto (fun dG : ℝ => -((dG + lam) ^ 2) / (4 * lam * kT)) l atBot := by
      have hcomp := tendsto_neg_atTop_atBot.comp hdiv
      simpa only [Function.comp_def, neg_div] using hcomp
    have hexp : Tendsto (fun dG : ℝ => Real.exp (-((dG + lam) ^ 2) / (4 * lam * kT))) l (nhds 0) :=
      Real.tendsto_exp_atBot.comp hneg
    have hmul := (tendsto_const_nhds (x := A)).mul hexp
    rw [mul_zero] at hmul
    exact hmul
  exact ⟨hexp_of htop_sq, hexp_of hbot_sq⟩

/-- **Marcus activation factor as a function of bath reorganisation energy `λ ≥ 0`** (extended by
`0` at `λ = 0`) for fixed exergonic driving `dG < 0`: vanishes at `λ = 0` (bath cannot absorb
energy mismatch), peaks uniquely at `λ = -dG`, and decays to `0` as `λ → ∞` (reorganisation barrier
grows linearly in `λ`). -/
def marcusLambdaProfile (dG kT lam : ℝ) : ℝ :=
  if lam ≤ 0 then 0 else Real.exp (-((dG + lam) ^ 2) / (4 * lam * kT))

/-- Two-sided bath-coupling optimum of `marcusLambdaProfile` at `λ = -ΔG°` for exergonic `ΔG° < 0`. -/
theorem marcusLambdaProfile_optimum {dG kT : ℝ} (hdG : dG < 0) (hkT : 0 < kT) :
    marcusLambdaProfile dG kT 0 = 0 ∧
      marcusLambdaProfile dG kT (-dG) = 1 ∧
      (∀ lam, 0 ≤ lam → lam ≠ -dG → marcusLambdaProfile dG kT lam < marcusLambdaProfile dG kT (-dG)) ∧
      Tendsto (marcusLambdaProfile dG kT) atTop (nhds 0) := by
  have hneg : 0 < -dG := neg_pos.mpr hdG
  have hat : marcusLambdaProfile dG kT (-dG) = 1 := by
    simp [marcusLambdaProfile, not_le.mpr hneg]
  refine ⟨by simp [marcusLambdaProfile], hat, ?_, ?_⟩
  · intro lam hlam hne
    rw [hat]
    unfold marcusLambdaProfile
    by_cases h0 : lam ≤ 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]
      have hlam_pos : 0 < lam := lt_of_not_ge h0
      have hden : 0 < 4 * lam * kT := by positivity
      have hsum : dG + lam ≠ 0 := by intro h; exact hne (by linarith)
      have hexp : -((dG + lam) ^ 2) / (4 * lam * kT) < 0 :=
        div_neg_of_neg_of_pos (neg_lt_zero.mpr (sq_pos_of_ne_zero hsum)) hden
      simpa using Real.exp_lt_exp.mpr hexp
  · have heq :
        marcusLambdaProfile dG kT =ᶠ[atTop]
          (fun lam => Real.exp (-((dG + lam) ^ 2) / (4 * lam * kT))) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
      simp [marcusLambdaProfile, not_le.mpr hlam]
    rw [tendsto_congr' heq]
    have hlinear : Tendsto (fun lam : ℝ => (dG + lam) ^ 2 / (4 * lam * kT)) atTop atTop := by
      have hge : ∀ᶠ lam in atTop, (lam + 2 * dG) / (4 * kT) ≤ (dG + lam) ^ 2 / (4 * lam * kT) := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
        have h1 : 0 < 4 * kT := by positivity
        have h2 : 0 < 4 * lam * kT := by positivity
        rw [div_le_div_iff₀ h1 h2]
        nlinarith [sq_nonneg dG, hlam, hkT]
      have hlin : Tendsto (fun lam : ℝ => (lam + 2 * dG) / (4 * kT)) atTop atTop :=
        (tendsto_atTop_add_const_right atTop (2 * dG) tendsto_id).atTop_div_const (by positivity)
      exact tendsto_atTop_mono' atTop hge hlin
    have hneg_lim : Tendsto (fun lam : ℝ => -((dG + lam) ^ 2) / (4 * lam * kT)) atTop atBot := by
      have hcomp := tendsto_neg_atTop_atBot.comp hlinear
      simpa only [Function.comp_def, neg_div] using hcomp
    exact Real.tendsto_exp_atBot.comp hneg_lim

end MarcusTheory

/-! ## Section 5: Part (d) — Kinetic Proofreading and Thermodynamic Cost

Formalises Hopfield (1974), Ninio (1975), Bennett (1979), Ehrenberg & Blomberg (1980), and
Murugan–Huse–Leibler (2012), and connects multi-stage
proofreading to the spine's `Unification.Registration.Registrar` (each extra proofreading stage is
a paid irreversible registration; error falls geometrically in the number of paid checks).
-/

section KineticProofreading

/-- Equilibrium (Boltzmann) discrimination error floor for binding free-energy gap `D = ΔG_W - ΔG_R`:
`f_eq = exp(-D / kT)`. -/
def eqError (D kT : ℝ) : ℝ :=
  Real.exp (-D / kT)

/-- For positive binding discrimination `D > 0` and thermal scale `kT > 0`, `0 < f_eq < 1`. -/
theorem eqError_mem_Ioo {D kT : ℝ} (hD : 0 < D) (hkT : 0 < kT) :
    0 < eqError D kT ∧ eqError D kT < 1 := by
  refine ⟨Real.exp_pos _, ?_⟩
  unfold eqError
  have hneg : -D / kT < 0 := div_neg_of_neg_of_pos (neg_lt_zero.mpr hD) hkT
  simpa using Real.exp_lt_exp.mpr hneg

/-- Minimum achievable error fraction after `m` strongly driven Hopfield kinetic-proofreading steps:
`f_min(m) = f_eq^(m + 1)`. -/
def hopfieldError (D kT : ℝ) (m : ℕ) : ℝ :=
  (eqError D kT) ^ (m + 1)

/-- At `m = 0` (no proofreading), the error floor is the equilibrium Boltzmann bound `f_eq`. -/
theorem hopfieldError_zero (D kT : ℝ) :
    hopfieldError D kT 0 = eqError D kT := by
  simp [hopfieldError]

/-- At `m = 1` (one Hopfield proofreading step), the error floor squares to `f_eq^2`. -/
theorem hopfieldError_one (D kT : ℝ) :
    hopfieldError D kT 1 = (eqError D kT) ^ 2 := by
  simp [hopfieldError]

/-- Exponential form: `f_min(m) = exp(-(m + 1) D / kT)`. -/
theorem hopfieldError_eq_exp (D kT : ℝ) (m : ℕ) :
    hopfieldError D kT m = Real.exp (-(((m + 1 : ℕ) : ℝ) * D) / kT) := by
  unfold hopfieldError eqError
  rw [← Real.exp_nat_mul]
  congr 1
  ring

/-- Error falls strictly geometrically with each additional paid proofreading check `m`, and
converges to `0` as `m → ∞`. -/
theorem hopfieldError_geometric_decay {D kT : ℝ} (hD : 0 < D) (hkT : 0 < kT) :
    StrictAnti (hopfieldError D kT) ∧
      (∀ m, hopfieldError D kT (m + 1) = eqError D kT * hopfieldError D kT m) ∧
      Tendsto (hopfieldError D kT) atTop (nhds 0) := by
  obtain ⟨hf0, hf1⟩ := eqError_mem_Ioo hD hkT
  refine ⟨?_, ?_, ?_⟩
  · intro m₁ m₂ hlt
    unfold hopfieldError
    exact pow_lt_pow_right_of_lt_one₀ hf0 hf1 (by omega)
  · intro m
    simp [hopfieldError, pow_succ, mul_comm]
  · have hpow : Tendsto (fun m : ℕ => (eqError D kT) ^ m) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hf0.le hf1
    have hshift : Tendsto (fun m : ℕ => (eqError D kT) ^ (m + 1)) atTop (nhds 0) :=
      hpow.comp (tendsto_add_atTop_nat 1)
    exact hshift

/-- **Exact 1-stage finite-dissipation Hopfield / Ehrenberg–Blomberg error floor** at chemical
driving free energy `Δμ ≥ 0` (dimensionless drive `Γ = exp(Δμ / kT)`):
`f_min(Δμ) = f_eq * ((1 + √(f_eq Γ)) / (√Γ + √f_eq))^2`. -/
def drivenErrorFloor (f_eq kT dmu : ℝ) : ℝ :=
  f_eq * ((1 + Real.sqrt (f_eq * Real.exp (dmu / kT))) /
    (Real.sqrt (Real.exp (dmu / kT)) + Real.sqrt f_eq)) ^ 2

/-- At equilibrium (`Δμ = 0`), no proofreading enhancement is possible: `f_min(0) = f_eq`. -/
theorem drivenErrorFloor_at_zero {f_eq kT : ℝ} (hf0 : 0 < f_eq) :
    drivenErrorFloor f_eq kT 0 = f_eq := by
  unfold drivenErrorFloor
  have hden : 1 + Real.sqrt f_eq ≠ 0 := by positivity
  simp [zero_div, Real.exp_zero, Real.sqrt_one, mul_one, div_self hden]

/-- For every finite drive `Δμ ≥ 0` and `0 < f_eq < 1`:
1. `f_eq^2 < drivenErrorFloor f_eq kT dmu ≤ f_eq` (strictly below `f_eq` iff `dmu > 0`),
2. **Boltzmann drive bound:** `f_eq * exp(-dmu / kT) ≤ drivenErrorFloor f_eq kT dmu`. -/
theorem drivenErrorFloor_bounds {f_eq kT dmu : ℝ}
    (hf0 : 0 < f_eq) (hf1 : f_eq < 1) (hkT : 0 < kT) (hdmu : 0 ≤ dmu) :
    f_eq ^ 2 < drivenErrorFloor f_eq kT dmu ∧
      drivenErrorFloor f_eq kT dmu ≤ f_eq ∧
      (0 < dmu → drivenErrorFloor f_eq kT dmu < f_eq) ∧
      f_eq * Real.exp (-dmu / kT) ≤ drivenErrorFloor f_eq kT dmu := by
  set Γ := Real.exp (dmu / kT) with hΓ_def
  have hΓ_ge1 : 1 ≤ Γ := Real.one_le_exp (div_nonneg hdmu hkT.le)
  have hΓ_pos : 0 < Γ := lt_of_lt_of_le zero_lt_one hΓ_ge1
  have hsf_pos : 0 < Real.sqrt f_eq := Real.sqrt_pos.mpr hf0
  have hsf_lt1 : Real.sqrt f_eq < 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt hf0.le hf1
  have hsΓ_ge1 : 1 ≤ Real.sqrt Γ := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hΓ_ge1
  have hsΓ_pos : 0 < Real.sqrt Γ := lt_of_lt_of_le zero_lt_one hsΓ_ge1
  have hprod : Real.sqrt (f_eq * Γ) = Real.sqrt f_eq * Real.sqrt Γ := Real.sqrt_mul hf0.le Γ
  have hden : 0 < Real.sqrt Γ + Real.sqrt f_eq := add_pos hsΓ_pos hsf_pos
  have hratio_gt : Real.sqrt f_eq < (1 + Real.sqrt (f_eq * Γ)) / (Real.sqrt Γ + Real.sqrt f_eq) := by
    rw [lt_div_iff₀ hden, hprod]
    nlinarith [Real.sq_sqrt hf0.le]
  have hratio_le1 : (1 + Real.sqrt (f_eq * Γ)) / (Real.sqrt Γ + Real.sqrt f_eq) ≤ 1 := by
    rw [div_le_one hden, hprod]
    nlinarith
  have hratio_ge_inv : (Real.sqrt Γ)⁻¹ ≤ (1 + Real.sqrt (f_eq * Γ)) / (Real.sqrt Γ + Real.sqrt f_eq) := by
    rw [le_div_iff₀ hden, hprod]
    have hmul : (Real.sqrt Γ)⁻¹ * (Real.sqrt Γ + Real.sqrt f_eq) = 1 + (Real.sqrt Γ)⁻¹ * Real.sqrt f_eq := by
      field_simp [hsΓ_pos.ne']
    rw [hmul]
    have h1 : (Real.sqrt Γ)⁻¹ ≤ Real.sqrt Γ := by
      have : 1 ≤ Real.sqrt Γ * Real.sqrt Γ := by nlinarith
      exact (inv_le_iff_one_le_mul₀ hsΓ_pos).mpr (by linarith)
    nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold drivenErrorFloor
    rw [← hΓ_def]
    have hsq : f_eq < ((1 + Real.sqrt (f_eq * Γ)) / (Real.sqrt Γ + Real.sqrt f_eq)) ^ 2 := by
      have := sq_lt_sq' (by linarith) hratio_gt
      rwa [Real.sq_sqrt hf0.le] at this
    nlinarith
  · unfold drivenErrorFloor
    rw [← hΓ_def]
    have hsq : ((1 + Real.sqrt (f_eq * Γ)) / (Real.sqrt Γ + Real.sqrt f_eq)) ^ 2 ≤ 1 := by
      have hpos : 0 ≤ (1 + Real.sqrt (f_eq * Γ)) / (Real.sqrt Γ + Real.sqrt f_eq) :=
        div_nonneg (by positivity) hden.le
      nlinarith
    nlinarith
  · intro hdmu_pos
    have hΓ_gt1 : 1 < Γ := Real.one_lt_exp_iff.mpr (div_pos hdmu_pos hkT)
    have hsΓ_gt1 : 1 < Real.sqrt Γ := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt zero_le_one hΓ_gt1
    have hratio_lt1 : (1 + Real.sqrt (f_eq * Γ)) / (Real.sqrt Γ + Real.sqrt f_eq) < 1 := by
      rw [div_lt_one hden, hprod]
      nlinarith
    unfold drivenErrorFloor
    rw [← hΓ_def]
    have hpos : 0 ≤ (1 + Real.sqrt (f_eq * Γ)) / (Real.sqrt Γ + Real.sqrt f_eq) :=
      div_nonneg (by positivity) hden.le
    have hsq : ((1 + Real.sqrt (f_eq * Γ)) / (Real.sqrt Γ + Real.sqrt f_eq)) ^ 2 < 1 := by
      nlinarith
    nlinarith
  · unfold drivenErrorFloor
    rw [← hΓ_def]
    have hinv_eq : Real.exp (-dmu / kT) = ((Real.sqrt Γ)⁻¹) ^ 2 := by
      rw [neg_div, Real.exp_neg, inv_pow, Real.sq_sqrt hΓ_pos.le, ← hΓ_def]
    rw [hinv_eq]
    have hsq : ((Real.sqrt Γ)⁻¹) ^ 2 ≤
        ((1 + Real.sqrt (f_eq * Γ)) / (Real.sqrt Γ + Real.sqrt f_eq)) ^ 2 := by
      have hnn : 0 ≤ (Real.sqrt Γ)⁻¹ := inv_nonneg.mpr hsΓ_pos.le
      nlinarith
    exact mul_le_mul_of_nonneg_left hsq hf0.le

/-- **Thermodynamic cost lower bound per proofreading step (Bennett 1979; Ehrenberg & Blomberg
1980; Sartori & Pigolotti 2013):**
if a 1-step proofreading scheme driven by free energy `dmu ≥ 0` achieves error `f > 0`
(`drivenErrorFloor f_eq kT dmu ≤ f`), then the free energy dissipated per cycle satisfies
`kT * log (f_eq / f) ≤ dmu` (strictly positive whenever `f < f_eq`). -/
theorem proofreading_free_energy_lower_bound {f_eq kT dmu f : ℝ}
    (hf0 : 0 < f_eq) (hf1 : f_eq < 1) (hkT : 0 < kT) (hdmu : 0 ≤ dmu) (hf : 0 < f)
    (hach : drivenErrorFloor f_eq kT dmu ≤ f) :
    kT * Real.log (f_eq / f) ≤ dmu := by
  have hboltz : f_eq * Real.exp (-dmu / kT) ≤ f :=
    le_trans (drivenErrorFloor_bounds hf0 hf1 hkT hdmu).2.2.2 hach
  have hdiv : f_eq / f ≤ Real.exp (dmu / kT) := by
    have hexp_pos : 0 < Real.exp (dmu / kT) := Real.exp_pos _
    rw [div_le_iff₀ hf]
    have hmul := mul_le_mul_of_nonneg_right hboltz hexp_pos.le
    have hcancel : Real.exp (-dmu / kT) * Real.exp (dmu / kT) = 1 := by
      rw [← Real.exp_add, show -dmu / kT + dmu / kT = 0 by ring, Real.exp_zero]
    calc
      f_eq = f_eq * (Real.exp (-dmu / kT) * Real.exp (dmu / kT)) := by rw [hcancel, mul_one]
      _ = f_eq * Real.exp (-dmu / kT) * Real.exp (dmu / kT) := by ring
      _ ≤ f * Real.exp (dmu / kT) := hmul
      _ = Real.exp (dmu / kT) * f := by ring
  have hlog : Real.log (f_eq / f) ≤ dmu / kT := by
    calc
      Real.log (f_eq / f) ≤ Real.log (Real.exp (dmu / kT)) :=
        Real.log_le_log (div_pos hf0 hf) hdiv
      _ = dmu / kT := Real.log_exp _
  have hmul := mul_le_mul_of_nonneg_left hlog hkT.le
  rwa [mul_div_cancel₀ _ hkT.ne'] at hmul

/-- **Sharp Ehrenberg–Blomberg dissipation bound:** for any sub-equilibrium achievable error
`f_eq^2 < f ≤ f_eq`, the required drive satisfies
`2 * kT * log (√f_eq * (1 - √f) / (√f - f_eq)) ≤ dmu`, which diverges as `f → f_eq^2`. -/
theorem proofreading_sharp_dissipation_bound {f_eq kT dmu f : ℝ}
    (hf0 : 0 < f_eq) (hf1 : f_eq < 1) (hkT : 0 < kT)
    (hf_lo : f_eq ^ 2 < f) (hf_hi : f ≤ f_eq)
    (hach : drivenErrorFloor f_eq kT dmu ≤ f) :
    2 * kT * Real.log (Real.sqrt f_eq * (1 - Real.sqrt f) / (Real.sqrt f - f_eq)) ≤ dmu := by
  set Γ := Real.exp (dmu / kT) with hΓ_def
  have hΓ_pos : 0 < Γ := Real.exp_pos _
  have hsΓ_pos : 0 < Real.sqrt Γ := Real.sqrt_pos.mpr hΓ_pos
  have hf_pos : 0 < f := lt_trans (sq_pos_of_pos hf0) hf_lo
  have hsf_pos : 0 < Real.sqrt f := Real.sqrt_pos.mpr hf_pos
  have hsf_lt1 : Real.sqrt f < 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt hf_pos.le (lt_of_le_of_lt hf_hi hf1)
  have hsf_gt_feq : f_eq < Real.sqrt f := by
    rw [← Real.sqrt_sq hf0.le]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hf_lo
  have hden_pos : 0 < Real.sqrt Γ + Real.sqrt f_eq := by positivity
  have hratio_le :
      Real.sqrt f_eq * ((1 + Real.sqrt (f_eq * Γ)) / (Real.sqrt Γ + Real.sqrt f_eq)) ≤
        Real.sqrt f := by
    have hsq_le :
        (Real.sqrt f_eq * ((1 + Real.sqrt (f_eq * Γ)) / (Real.sqrt Γ + Real.sqrt f_eq))) ^ 2 ≤
          (Real.sqrt f) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hf0.le, Real.sq_sqrt hf_pos.le]
      exact hach
    nlinarith [mul_nonneg (Real.sqrt_nonneg f_eq) (div_nonneg (by positivity : 0 ≤ 1 + Real.sqrt (f_eq * Γ)) hden_pos.le)]
  have hprod : Real.sqrt (f_eq * Γ) = Real.sqrt f_eq * Real.sqrt Γ := Real.sqrt_mul hf0.le Γ
  have hlin :
      Real.sqrt f_eq * (1 - Real.sqrt f) ≤ (Real.sqrt f - f_eq) * Real.sqrt Γ := by
    have h1 := mul_le_mul_of_nonneg_right hratio_le hden_pos.le
    rw [mul_div_assoc', div_mul_cancel₀ _ hden_pos.ne', hprod] at h1
    have hsqf : Real.sqrt f_eq * Real.sqrt f_eq = f_eq := Real.mul_self_sqrt hf0.le
    nlinarith [h1, hsqf]
  have hdiv_le : Real.sqrt f_eq * (1 - Real.sqrt f) / (Real.sqrt f - f_eq) ≤ Real.sqrt Γ :=
    (div_le_iff₀ (sub_pos.mpr hsf_gt_feq)).mpr (by linarith)
  have harg_pos : 0 < Real.sqrt f_eq * (1 - Real.sqrt f) / (Real.sqrt f - f_eq) :=
    div_pos (mul_pos (Real.sqrt_pos.mpr hf0) (sub_pos.mpr hsf_lt1)) (sub_pos.mpr hsf_gt_feq)
  have hlog_rt :
      Real.log (Real.sqrt f_eq * (1 - Real.sqrt f) / (Real.sqrt f - f_eq)) ≤ dmu / (2 * kT) := by
    calc
      Real.log (Real.sqrt f_eq * (1 - Real.sqrt f) / (Real.sqrt f - f_eq))
          ≤ Real.log (Real.sqrt Γ) := Real.log_le_log harg_pos hdiv_le
      _ = Real.log Γ / 2 := Real.log_sqrt hΓ_pos.le
      _ = dmu / (2 * kT) := by rw [hΓ_def, Real.log_exp]; ring
  have hmul := mul_le_mul_of_nonneg_left hlog_rt (show (0 : ℝ) ≤ 2 * kT by positivity)
  have hcancel : 2 * kT * (dmu / (2 * kT)) = dmu := by field_simp [hkT.ne']
  linarith

/-- **Certainty-front & `Registration.Registrar` duality for multi-stage proofreading:**
when a proofreading chain performs `m` distinct irreversible check registrations recorded in a
`Registration.Registrar` (`R.card = m`), the Landauer heat dissipated grows at least linearly in `m`
(`m * kT * log 2 ≤ reg.recordHeat R`), while the Hopfield error floor falls geometrically as
`f_eq^(m + 1) = exp(-(m + 1) D / kT)` — the exact cost-vs-error trade-off of a paid certainty
front (`CONJECTURE`). -/
theorem proofreading_certainty_front_registrar {Cell : Type*}
    (reg : Registration.Registrar Cell) (R : Finset Cell) {D : ℝ} (hD : 0 < D) :
    ((R.card : ℝ) * (reg.kT * Real.log 2) ≤ reg.recordHeat R) ∧
      hopfieldError D reg.kT R.card = Real.exp (-(((R.card + 1 : ℕ) : ℝ) * D) / reg.kT) ∧
      (∀ c : Cell, c ∉ R →
        hopfieldError D reg.kT (R.card + 1) = eqError D reg.kT * hopfieldError D reg.kT R.card ∧
        hopfieldError D reg.kT (R.card + 1) < hopfieldError D reg.kT R.card) := by
  obtain ⟨hf0, hf1⟩ := eqError_mem_Ioo hD reg.hkT
  refine ⟨reg.recordHeat_ge_card_mul_landauer R,
    hopfieldError_eq_exp D reg.kT R.card,
    fun _ _ => ⟨by simp [hopfieldError, pow_succ, mul_comm], ?_⟩⟩
  exact (hopfieldError_geometric_decay hD reg.hkT).1 (Nat.lt_succ_self R.card)

end KineticProofreading

/-! ## Section 6: Part (e) — Unified Interior-Optimum Framework and Spine Links

Packages the shared two-sided decay and strict interior maximum across:
- **(a)** ENAQT (both Lorentzian hopping rate and the 3-site Haken–Strobl dark-state network),
- **(b)** Kramers turnover (energy-diffusion vs. spatial-diffusion),
- **(c)** Marcus electron transfer (normal vs. inverted regions, plus reorganisation-energy profile),
- **Entanglement-bubble / alignment-edge profile** `g ↦ g * exp(-c * g^2)` (`Unification.EntanglementSharedStructure`),
- **Near-threshold stochastic resonance** already proved in `Unification.ThresholdRecord`.
-/

section UnifiedOptimum

/-- **Two-sided interior optimum on `[0, ∞)`:**
a nonnegative-parameter response `f : ℝ → ℝ` vanishes at zero coupling (`f 0 = 0`), decays to `0`
at infinite coupling (`f x → 0` as `x → ∞`), and attains a strictly positive, unique strict global
maximum at an interior point `x_opt > 0`. -/
def HasInteriorOptimumOnIoi (f : ℝ → ℝ) (x_opt : ℝ) : Prop :=
  0 < x_opt ∧
    0 < f x_opt ∧
    f 0 = 0 ∧
    (∀ x, 0 ≤ x → x ≠ x_opt → f x < f x_opt) ∧
    Tendsto f atTop (nhds 0)

/-- **Two-sided interior optimum on `ℝ`:**
a driving-force response `f : ℝ → ℝ` decays to `0` at both `x → -∞` and `x → +∞`, and attains a
strictly positive, unique strict global maximum at `x_opt ∈ ℝ`. -/
def HasInteriorOptimumOnReal (f : ℝ → ℝ) (x_opt : ℝ) : Prop :=
  0 < f x_opt ∧
    (∀ x, x ≠ x_opt → f x < f x_opt) ∧
    Tendsto f atBot (nhds 0) ∧
    Tendsto f atTop (nhds 0)

/-- Every `rationalTurnover α A B C` with `α, A, C > 0` and `B ≥ 0` satisfies
`HasInteriorOptimumOnIoi` at `x_opt = √(A / C)`. -/
theorem rationalTurnover_hasInteriorOptimum {α A B C : ℝ}
    (hα : 0 < α) (hA : 0 < A) (hB : 0 ≤ B) (hC : 0 < C) :
    HasInteriorOptimumOnIoi (rationalTurnover α A B C) (rationalTurnoverOpt A C) :=
  ⟨rationalTurnoverOpt_pos hA hC,
   rationalTurnover_pos hα hA hB hC (rationalTurnoverOpt_pos hA hC),
   rationalTurnover_zero α A B C,
   fun _ hx hne => rationalTurnover_lt_opt_of_ne hα hA hB hC hx hne,
   rationalTurnover_tendsto_atTop_zero hC⟩

/-- **Entanglement-bubble / intermediate-coupling profile** (`Unification.EntanglementSharedStructure`):
`bubbleProfile c g = g * exp(-c * g^2)`.
Weak coupling (`g = 0`) shares no structure (`= 0`); strong coupling (`g → ∞`) crosses threshold /
dephases exponentially (`→ 0`); maximum shared structure sits at `g* = 1 / √(2 c)`. -/
def bubbleProfile (c g : ℝ) : ℝ :=
  g * Real.exp (-c * g ^ 2)

/-- Optimal coupling `g* = 1 / √(2 c)` for the entanglement-bubble profile. -/
def bubbleOptCoupling (c : ℝ) : ℝ :=
  1 / Real.sqrt (2 * c)

/-- The entanglement-bubble coupling profile satisfies `HasInteriorOptimumOnIoi` at
`g* = 1 / √(2 c)`. -/
theorem bubbleProfile_hasInteriorOptimum {c : ℝ} (hc : 0 < c) :
    HasInteriorOptimumOnIoi (bubbleProfile c) (bubbleOptCoupling c) := by
  have h2c : 0 < 2 * c := by positivity
  have hopt_pos : 0 < bubbleOptCoupling c := div_pos one_pos (Real.sqrt_pos.mpr h2c)
  have hopt_sq : (bubbleOptCoupling c) ^ 2 = 1 / (2 * c) := by
    unfold bubbleOptCoupling
    rw [div_pow, one_pow, Real.sq_sqrt h2c.le]
  have hpeak_pos : 0 < bubbleProfile c (bubbleOptCoupling c) :=
    mul_pos hopt_pos (Real.exp_pos _)
  refine ⟨hopt_pos, hpeak_pos, by simp [bubbleProfile], ?_, ?_⟩
  · intro g hg hne
    by_cases hg0 : g = 0
    · simpa [hg0, bubbleProfile] using hpeak_pos
    · have hg_pos : 0 < g := lt_of_le_of_ne hg (Ne.symm hg0)
      -- Compare squares via `exp(u) > 1 + u` for `u = 2 c g^2 - 1 ≠ 0`
      set u : ℝ := 2 * c * g ^ 2 - 1 with hu_def
      have hu_ne : u ≠ 0 := by
        intro hu0
        have hgsq : g ^ 2 = (bubbleOptCoupling c) ^ 2 := by
          rw [hopt_sq]
          have : 2 * c * g ^ 2 = 1 := by linarith
          field_simp [h2c.ne']
          linarith
        have heq : g = bubbleOptCoupling c := by
          nlinarith [sq_eq_sq₀ hg_pos.le hopt_pos.le |>.mp hgsq]
        exact hne heq
      have hexp_gt : 1 + u < Real.exp u := by
        have h := Real.add_one_lt_exp hu_ne
        linarith
      -- `1 + u = 2 c g^2 = g^2 / g*^2` and `exp(u) = exp(2 c g^2 - 1)`
      have hsq_lt : (bubbleProfile c g) ^ 2 < (bubbleProfile c (bubbleOptCoupling c)) ^ 2 := by
        unfold bubbleProfile
        rw [mul_pow, mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul, hopt_sq]
        have h1 : (2 : ℕ) * (-c * (1 / (2 * c))) = -1 := by
          push_cast; field_simp [hc.ne']
        have h2 : (2 : ℕ) * (-c * g ^ 2) = -(2 * c * g ^ 2) := by push_cast; ring
        rw [h1, h2]
        have hexp_pos : 0 < Real.exp (-(2 * c * g ^ 2)) := Real.exp_pos _
        have hrel : Real.exp (-1 : ℝ) = Real.exp (-(2 * c * g ^ 2)) * Real.exp u := by
          rw [← Real.exp_add, hu_def]
          congr 1; ring
        rw [hrel]
        have hmul : 2 * c * g ^ 2 < Real.exp u := by linarith [hexp_gt]
        have hdiv : g ^ 2 < (1 / (2 * c)) * Real.exp u := by
          rw [one_div, inv_mul_eq_div, lt_div_iff₀ h2c]
          linarith
        nlinarith [mul_lt_mul_of_pos_left hdiv hexp_pos]
      have hnn : 0 ≤ bubbleProfile c g := mul_nonneg hg (Real.exp_pos _).le
      nlinarith
  · -- `g * exp(-c g^2) ≤ 1 / (c g) → 0` using `1 + c g^2 ≤ exp(c g^2)`
    have hbound : ∀ᶠ g in atTop, 0 ≤ bubbleProfile c g ∧ bubbleProfile c g ≤ (c * g)⁻¹ := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with g hg
      have hnn : 0 ≤ bubbleProfile c g := mul_nonneg hg.le (Real.exp_pos _).le
      refine ⟨hnn, ?_⟩
      unfold bubbleProfile
      have hcg2 : c * g ^ 2 ≤ Real.exp (c * g ^ 2) := by
        linarith [Real.add_one_le_exp (c * g ^ 2)]
      have hneg : Real.exp (-c * g ^ 2) = (Real.exp (c * g ^ 2))⁻¹ := by
        rw [show -c * g ^ 2 = -(c * g ^ 2) by ring, Real.exp_neg]
      rw [hneg]
      have hinv : (Real.exp (c * g ^ 2))⁻¹ ≤ (c * g ^ 2)⁻¹ :=
        inv_anti₀ (by positivity) hcg2
      calc
        g * (Real.exp (c * g ^ 2))⁻¹ ≤ g * (c * g ^ 2)⁻¹ := mul_le_mul_of_nonneg_left hinv hg.le
        _ = (c * g)⁻¹ := by field_simp [hc.ne', hg.ne']
    have htop_zero : Tendsto (fun g : ℝ => (c * g)⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_id.const_mul_atTop hc)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop_zero
      (hbound.mono fun _ h => h.1) (hbound.mono fun _ h => h.2)

/-- **Master Unification Theorem (Part (e)):**
Across all three transport/reaction mechanisms (a)–(c), the entanglement-bubble coupling profile,
and the spine's existing near-threshold stochastic-resonance model (`ThresholdRecord`), the
observable rate or shared information vanishes/decays at both extremes of bath coupling or driving
and attains a strictly positive interior maximum:
1. **(a1) ENAQT Lorentzian hopping rate** at `γ* = |Δ|`,
2. **(a2) 3-site Haken–Strobl dark-state transfer efficiency** at `γ* = threeSiteOptGamma J κ Γ`,
3. **(b) Kramers turnover rate** at `γ* = √(c_sd / c_ed)`,
4. **(c1) Marcus electron-transfer rate vs. driving force `ΔG°`** at `ΔG° = -λ`,
5. **(c2) Marcus activation profile vs. bath reorganisation energy `λ`** at `λ = -ΔG°` (`ΔG° < 0`),
6. **(Spine: entanglement bubble)** `bubbleProfile c` at `g* = 1 / √(2 c)`,
7. **(Spine: near-threshold optimum)** `ThresholdRecord.twoPointInformation` vanishes at spread `0`
   and all spreads `≥ 2`, and is strictly positive (`(3/4) log (4/3) > 0`) at intermediate spread `1`. -/
theorem unified_registration_transport_optima
    {J Δ κ Γ k_tst c_ed c_sd A lam kT dG_ex c : ℝ}
    (hJ : J ≠ 0) (hΔ : Δ ≠ 0) (hκ : 0 < κ) (hΓ : 0 < Γ)
    (hk : 0 < k_tst) (hed : 0 < c_ed) (hsd : 0 < c_sd)
    (hA : 0 < A) (hlam : 0 < lam) (hkT : 0 < kT) (hdG : dG_ex < 0) (hc : 0 < c) :
    HasInteriorOptimumOnIoi (enaqtLorentzian J Δ) |Δ| ∧
      HasInteriorOptimumOnIoi (threeSiteEfficiency J κ Γ) (threeSiteOptGamma J κ Γ) ∧
      HasInteriorOptimumOnIoi (kramersTurnover k_tst c_ed c_sd) (kramersOptFriction c_ed c_sd) ∧
      HasInteriorOptimumOnReal (marcusRate A lam kT) (-lam) ∧
      HasInteriorOptimumOnIoi (marcusLambdaProfile dG_ex kT) (-dG_ex) ∧
      HasInteriorOptimumOnIoi (bubbleProfile c) (bubbleOptCoupling c) ∧
      (ThresholdRecord.twoPointInformation 0 = 0 ∧
        0 < ThresholdRecord.twoPointInformation 1 ∧
        ∀ a, 2 ≤ a → ThresholdRecord.twoPointInformation a = 0) := by
  have hlor := enaqtLorentzian_turnover hJ hΔ
  have h3 := threeSiteEfficiency_turnover hJ hκ hΓ
  have hkr := kramersTurnover_properties hk hed hsd
  have hml := marcusLambdaProfile_optimum hdG hkT
  have hmt := marcusRate_tendsto_zero_both_ends (A := A) hlam hkT
  refine ⟨?_, ?_, ?_, ?_, ?_, bubbleProfile_hasInteriorOptimum hc, ?_⟩
  · exact ⟨abs_pos.mpr hΔ, hlor.2.2.1, hlor.1, hlor.2.2.2.1, hlor.2.2.2.2.2⟩
  · exact ⟨h3.2.1, h3.2.2.1, h3.1, h3.2.2.2.2.1, h3.2.2.2.2.2.2.2.1⟩
  · exact ⟨hkr.2.2.2.2.1, (hkr.2.2.2.1 _ hkr.2.2.2.2.1).1, hkr.1, hkr.2.2.2.2.2.1,
      hkr.2.2.2.2.2.2.2.2⟩
  · exact ⟨marcusRate_pos hA (-lam),
      fun _ hne => marcusRate_lt_peak_of_ne hA hlam hkT hne, hmt.2, hmt.1⟩
  · exact ⟨neg_pos.mpr hdG, by rw [hml.2.1]; norm_num, hml.1, hml.2.2.1, hml.2.2.2⟩
  · exact ⟨ThresholdRecord.twoPoint_endpoints.1,
      ThresholdRecord.variation_enables_record.2,
      ThresholdRecord.twoPoint_endpoints.2⟩

end UnifiedOptimum

end

end Unification.RegistrationAssistedTransport

-- Audit every theorem (standard three only: propext, Classical.choice, Quot.sound)
#print axioms Unification.RegistrationAssistedTransport.rationalTurnover_denom_pos
#print axioms Unification.RegistrationAssistedTransport.rationalTurnover_zero
#print axioms Unification.RegistrationAssistedTransport.rationalTurnover_pos
#print axioms Unification.RegistrationAssistedTransport.rationalTurnoverOpt_pos
#print axioms Unification.RegistrationAssistedTransport.rationalTurnover_at_opt
#print axioms Unification.RegistrationAssistedTransport.rationalTurnover_sub_eq_sq
#print axioms Unification.RegistrationAssistedTransport.rationalTurnover_le_opt
#print axioms Unification.RegistrationAssistedTransport.rationalTurnover_lt_opt_of_ne
#print axioms Unification.RegistrationAssistedTransport.rationalTurnover_sub_pair
#print axioms Unification.RegistrationAssistedTransport.rationalTurnover_strictMonoOn_below
#print axioms Unification.RegistrationAssistedTransport.rationalTurnover_strictAntiOn_above
#print axioms Unification.RegistrationAssistedTransport.rationalTurnover_tendsto_low_slope
#print axioms Unification.RegistrationAssistedTransport.rationalTurnover_tendsto_high_asymptote
#print axioms Unification.RegistrationAssistedTransport.rationalTurnover_tendsto_atTop_zero
#print axioms Unification.RegistrationAssistedTransport.enaqtLorentzian_eq_rationalTurnover
#print axioms Unification.RegistrationAssistedTransport.enaqtLorentzian_zero
#print axioms Unification.RegistrationAssistedTransport.enaqtLorentzian_turnover
#print axioms Unification.RegistrationAssistedTransport.threeSiteHam_isHermitian
#print axioms Unification.RegistrationAssistedTransport.threeSiteHam_mulVec_darkVec
#print axioms Unification.RegistrationAssistedTransport.threeSiteHam_mulVec_brightVec
#print axioms Unification.RegistrationAssistedTransport.commutator_threeSiteHam_darkState
#print axioms Unification.RegistrationAssistedTransport.darkState_trace_and_sq
#print axioms Unification.RegistrationAssistedTransport.darkState_posSemidef
#print axioms Unification.RegistrationAssistedTransport.hakenStroblDeph_trace_zero
#print axioms Unification.RegistrationAssistedTransport.hakenStroblDeph_eq_zero_iff
#print axioms Unification.RegistrationAssistedTransport.dephasing_breaks_dark_state
#print axioms Unification.RegistrationAssistedTransport.threeSiteA_pos
#print axioms Unification.RegistrationAssistedTransport.threeSiteB_pos
#print axioms Unification.RegistrationAssistedTransport.threeSiteC_pos
#print axioms Unification.RegistrationAssistedTransport.threeSiteEfficiency_solves_integrated_lindblad
#print axioms Unification.RegistrationAssistedTransport.threeSiteEfficiency_turnover
#print axioms Unification.RegistrationAssistedTransport.enaqt_dequantization_bridge
#print axioms Unification.RegistrationAssistedTransport.radicalPair_zeno_suppression
#print axioms Unification.RegistrationAssistedTransport.kTST_pos
#print axioms Unification.RegistrationAssistedTransport.kramersSD_eq_div
#print axioms Unification.RegistrationAssistedTransport.kramersSD_bounds
#print axioms Unification.RegistrationAssistedTransport.kramersSD_smoluchowski_asymptote
#print axioms Unification.RegistrationAssistedTransport.kramersTurnover_properties
#print axioms Unification.RegistrationAssistedTransport.kramers_reaction_is_threshold_registration
#print axioms Unification.RegistrationAssistedTransport.marcusRate_pos
#print axioms Unification.RegistrationAssistedTransport.marcusRate_at_neg_lam
#print axioms Unification.RegistrationAssistedTransport.marcusRate_le_peak
#print axioms Unification.RegistrationAssistedTransport.marcusRate_lt_peak_of_ne
#print axioms Unification.RegistrationAssistedTransport.marcusRate_normal_region_strictAntiOn
#print axioms Unification.RegistrationAssistedTransport.marcusRate_inverted_region_strictMonoOn
#print axioms Unification.RegistrationAssistedTransport.marcusRate_tendsto_zero_both_ends
#print axioms Unification.RegistrationAssistedTransport.marcusLambdaProfile_optimum
#print axioms Unification.RegistrationAssistedTransport.eqError_mem_Ioo
#print axioms Unification.RegistrationAssistedTransport.hopfieldError_zero
#print axioms Unification.RegistrationAssistedTransport.hopfieldError_one
#print axioms Unification.RegistrationAssistedTransport.hopfieldError_eq_exp
#print axioms Unification.RegistrationAssistedTransport.hopfieldError_geometric_decay
#print axioms Unification.RegistrationAssistedTransport.drivenErrorFloor_at_zero
#print axioms Unification.RegistrationAssistedTransport.drivenErrorFloor_bounds
#print axioms Unification.RegistrationAssistedTransport.proofreading_free_energy_lower_bound
#print axioms Unification.RegistrationAssistedTransport.proofreading_sharp_dissipation_bound
#print axioms Unification.RegistrationAssistedTransport.proofreading_certainty_front_registrar
#print axioms Unification.RegistrationAssistedTransport.rationalTurnover_hasInteriorOptimum
#print axioms Unification.RegistrationAssistedTransport.bubbleProfile_hasInteriorOptimum
#print axioms Unification.RegistrationAssistedTransport.unified_registration_transport_optima
