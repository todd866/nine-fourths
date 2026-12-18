import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic
import Unification.Rivals.Interface

/-!
# Rival 1: Hilbert-Space Fundamentalism

Models selected commitments using a unitary family, a supplied bipartite basis change
and a logarithmic transform of abstract correlations.

`MadDogSystem` supplies a density matrix `ρ₀` and a Hermitian matrix `H` on `ℂ^ι`.
`UnitaryEvolution` supplies unitary matrices `U t` independently of `H`, with `U 0 = 1`.
Conjugating `ρ₀` by each `U t` defines `evolvedState`. Neither continuity nor a
composition law is required. `SpectralLocalityHypothesis` supplies a unitary basis change for
fixed factors of sizes `a` and `b`. No spectral selection criterion is imposed.

`CCMMetricModel` starts with a positive symmetric correlation function `MI` bounded by
its diagonal value `I₀`. For `L > 0` it sets `d(x, y) = -L * log (MI(x, y) / I₀)`.
There is no link to a density matrix. Constant `MI = I₀` gives zero for every pair,
and the assumptions impose no triangle inequality.

## Summary of proved results
- **Derived properties of `CCMMetricModel`:** `ccmDistance_nonneg`, `ccmDistance_symm`,
  `ccmDistance_self_eq_zero`, `ccmDistance_antiMono`, `ccmDistance_tendsto_atTop`.
- `bridge_unitary_sector_matches_nine_fourths` proves that each unitary conjugation
  preserves purity and von Neumann entropy. Pinching strictly increases entropy
  exactly when at least one off-block entry of the conjugated state is nonzero.
- **Separating theorems:**
  - `entanglement_depends_on_bipartite_basis` (via
    `EntanglementSharedStructure.entanglement_is_cut_relative`: for any pure unit vector
    `ψ : Fin (a * b) → ℂ` with `a, b ≥ 2`, there exist two `SpectralLocalityHypothesis a b`
    factorisations under one of which `ψ` is a product state (`S = 0`) and under the other
    maximally entangled (`S = log (min a b)`)).
  - `unitary_evolution_no_intrinsic_arrow` (for every `MadDogSystem` and `UnitaryEvolution`,
    global von Neumann entropy change `S(ρ(t₂)) - S(ρ(t₁)) = 0` for all `t₁, t₂`).
  - `madDogSystem_nonempty_two_pow` (`MadDogSystem (Fin (2 ^ d))` is inhabited for
    every `d : ℕ`).
-/

namespace Unification.Rivals.HilbertFundamentalism

open Matrix Filter Topology
open Unification
open Unification.MeasurementAsErasure
open Unification.EntanglementSharedStructure
open Unification.TripodRecord

noncomputable section

/-- A Hermitian matrix and density state on a finite-dimensional complex space,
with no prescribed spatial coordinates or tensor factorisation. -/
structure MadDogSystem (ι : Type*) [Fintype ι] [DecidableEq ι] where
  /-- Hamiltonian on `ℂ^ι`. -/
  H : Matrix ι ι ℂ
  /-- Hermiticity of the Hamiltonian (`Hᴴ = H`). -/
  isHermitian : H.IsHermitian
  /-- Global quantum state on `ℂ^ι`. -/
  ρ₀ : DensityMatrix ι

/-- An abstract family of unitary matrices indexed by `ℝ`, equal to the identity at zero.
The matrices need not depend on `H`, vary continuously or obey a composition law. -/
structure UnitaryEvolution (ι : Type*) [Fintype ι] [DecidableEq ι] where
  /-- Matrix at parameter `t : ℝ`. -/
  U : ℝ → Matrix ι ι ℂ
  /-- Unitarity `U(t)ᴴ U(t) = I` for every `t`. -/
  isUnitary : ∀ t : ℝ, (U t)ᴴ * U t = 1
  /-- Identity at `t = 0`. -/
  zero_eq_one : U 0 = 1

/-- State of a `MadDogSystem` at parameter `t` under global unitary evolution. -/
def evolvedState {ι : Type*} [Fintype ι] [DecidableEq ι]
    (sys : MadDogSystem ι) (ev : UnitaryEvolution ι) (t : ℝ) : DensityMatrix ι :=
  unitaryConjDensity (ev.isUnitary t) sys.ρ₀

/-- A supplied unitary change of basis for bipartite coefficients of shape `a × b`.
The data include neither a Hamiltonian nor a rule for selecting a basis from its spectrum. -/
structure SpectralLocalityHypothesis (a b : ℕ) where
  /-- Basis change on the space of dimension `a * b`. -/
  V : Matrix (Fin (a * b)) (Fin (a * b)) ℂ
  /-- Unitarity of the basis change. -/
  isUnitary : IsUnitary V

/-- Data for a logarithmic transform of abstract correlations on `V`.
The correlation values need not arise from quantum mutual information, and the
transform need not separate distinct points or satisfy the triangle inequality. -/
structure CCMMetricModel (V : Type*) where
  /-- Scale factor `L > 0`. -/
  L : ℝ
  /-- Positivity of the scale factor. -/
  hL : 0 < L
  /-- Upper bound `I₀ > 0` for the correlations. -/
  I₀ : ℝ
  /-- Positivity of the upper bound. -/
  hI₀ : 0 < I₀
  /-- Abstract pairwise correlation on `V`. -/
  MI : V → V → ℝ
  /-- Symmetry of the correlation. -/
  mi_symm : ∀ x y, MI x y = MI y x
  /-- Strict positivity for every pair. -/
  mi_pos : ∀ x y, 0 < MI x y
  /-- Every correlation is at most `I₀`. -/
  mi_le_max : ∀ x y, MI x y ≤ I₀
  /-- Self-correlation attains `I₀`. -/
  mi_self : ∀ x, MI x x = I₀

/-- Logarithmic correlation transform `d(x, y) = -L * log (MI(x, y) / I₀)`. -/
def CCMMetricModel.dist {V : Type*} (m : CCMMetricModel V) (x y : V) : ℝ :=
  -m.L * Real.log (m.MI x y / m.I₀)

/-! ## Section 1: Properties of the logarithmic transform -/

/-- The bounds `0 < MI(x, y) ≤ I₀` make the transform nonnegative. -/
theorem ccmDistance_nonneg {V : Type*} (m : CCMMetricModel V) (x y : V) :
    0 ≤ m.dist x y := by
  unfold CCMMetricModel.dist
  have hdiv_pos : 0 < m.MI x y / m.I₀ := div_pos (m.mi_pos x y) m.hI₀
  have hdiv_le : m.MI x y / m.I₀ ≤ 1 := (div_le_one m.hI₀).mpr (m.mi_le_max x y)
  have hlog_nonpos : Real.log (m.MI x y / m.I₀) ≤ 0 := Real.log_nonpos hdiv_pos.le hdiv_le
  nlinarith [m.hL]

/-- Symmetric correlations give `d(x, y) = d(y, x)`. -/
theorem ccmDistance_symm {V : Type*} (m : CCMMetricModel V) (x y : V) :
    m.dist x y = m.dist y x := by
  unfold CCMMetricModel.dist
  rw [m.mi_symm x y]

/-- **CCM zero self-distance:** maximal self-correlation `MI(x, x) = I₀` yields `d(x, x) = 0`. -/
theorem ccmDistance_self_eq_zero {V : Type*} (m : CCMMetricModel V) (x : V) :
    m.dist x x = 0 := by
  unfold CCMMetricModel.dist
  rw [m.mi_self x, div_self m.hI₀.ne', Real.log_one, mul_zero]

/-- The pair with strictly higher correlation has strictly smaller `dist`. -/
theorem ccmDistance_antiMono {V : Type*} (m : CCMMetricModel V) {x₁ y₁ x₂ y₂ : V}
    (hlt : m.MI x₁ y₁ < m.MI x₂ y₂) :
    m.dist x₂ y₂ < m.dist x₁ y₁ := by
  unfold CCMMetricModel.dist
  have hdiv1 : 0 < m.MI x₁ y₁ / m.I₀ := div_pos (m.mi_pos x₁ y₁) m.hI₀
  have hdiv_lt : m.MI x₁ y₁ / m.I₀ < m.MI x₂ y₂ / m.I₀ := div_lt_div_of_pos_right hlt m.hI₀
  have hlog_lt : Real.log (m.MI x₁ y₁ / m.I₀) < Real.log (m.MI x₂ y₂ / m.I₀) :=
    Real.log_lt_log hdiv1 hdiv_lt
  nlinarith [m.hL]

/-- For positive `L` and `I₀`, the scalar transform diverges to `+∞` as `I → 0⁺`. -/
theorem ccmDistance_tendsto_atTop {L I₀ : ℝ} (hL : 0 < L) (hI₀ : 0 < I₀) :
    Tendsto (fun I : ℝ => -L * Real.log (I / I₀)) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
  have hdiv : Tendsto (fun I : ℝ => I / I₀) (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hcont : Tendsto (fun I : ℝ => I / I₀) (nhds (0 : ℝ)) (nhds (0 / I₀)) :=
        tendsto_id.div_const I₀
      rw [zero_div] at hcont
      exact hcont.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with I hI
      exact div_pos hI hI₀
  have hlog : Tendsto (fun I : ℝ => Real.log (I / I₀)) (nhdsWithin 0 (Set.Ioi 0)) atBot :=
    Real.tendsto_log_nhdsGT_zero.comp hdiv
  have hneg : Tendsto (fun x : ℝ => -L * x) atBot atTop := by
    rw [tendsto_atTop]
    intro b
    rw [eventually_atBot]
    refine ⟨-(b / L), fun x hx => ?_⟩
    have h1 : b / L ≤ -x := by linarith
    have h2 : b ≤ (-x) * L := (div_le_iff₀ hL).mp h1
    linarith
  exact hneg.comp hlog

/-! ## Section 2: Bridge to Nine-Fourths -/

/-- Conjugation by `ev.U t` preserves purity and von Neumann entropy. Pinching the
result strictly increases entropy exactly when some off-block entry is nonzero. -/
theorem bridge_unitary_sector_matches_nine_fourths {ι β : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype β] [DecidableEq β] (sys : MadDogSystem ι) (ev : UnitaryEvolution ι)
    (blk : ι → β) (t : ℝ) :
    purity (evolvedState sys ev t).mat = purity sys.ρ₀.mat ∧
    vonNeumannEntropy (evolvedState sys ev t) = vonNeumannEntropy sys.ρ₀ ∧
    (vonNeumannEntropy (evolvedState sys ev t) <
      vonNeumannEntropy (pinchDensity blk (evolvedState sys ev t)) ↔
      ∃ i j, blk i ≠ blk j ∧ (evolvedState sys ev t).mat i j ≠ 0) := by
  refine ⟨?_, ?_, ?_⟩
  · exact purity_unitaryConj (ev.isUnitary t) sys.ρ₀.mat
  · exact vonNeumann_unitaryConj (ev.isUnitary t) sys.ρ₀
  · exact vonNeumann_pinch_gt_iff blk (evolvedState sys ev t)

/-! ## Section 3: Separating Theorems -/

/-- For a unit vector in dimension `a * b` with `a, b ≥ 2`, one unitary basis change
gives a product state with shared dimension one and entropy zero. Another gives
shared dimension `min a b` and reduced entropy `log (min a b)`. -/
theorem entanglement_depends_on_bipartite_basis {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (ψ : Fin (a * b) → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1) :
    (∃ h_prod : SpectralLocalityHypothesis a b,
      IsProductState (bipartiteCoeff a b h_prod.V ψ) ∧
      sharedDim (bipartiteCoeff a b h_prod.V ψ) = 1 ∧
      vonNeumannEntropy
        (reducedLeft (bipartiteCoeff a b h_prod.V ψ)
          (bipartiteCoeff_isPureState a b h_prod.isUnitary hψ)) = 0) ∧
    (∃ h_max : SpectralLocalityHypothesis a b,
      sharedDim (bipartiteCoeff a b h_max.V ψ) = min a b ∧
      ¬ IsProductState (bipartiteCoeff a b h_max.V ψ) ∧
      vonNeumannEntropy
        (reducedLeft (bipartiteCoeff a b h_max.V ψ)
          (bipartiteCoeff_isPureState a b h_max.isUnitary hψ)) =
          Real.log ((min a b : ℕ) : ℝ)) := by
  rcases entanglement_is_cut_relative ha hb ψ hψ with
    ⟨⟨Vp, hVp, h1, h2, h3⟩, ⟨Vm, hVm, g1, g2, g3⟩⟩
  exact ⟨⟨⟨Vp, hVp⟩, h1, h2, h3⟩, ⟨⟨Vm, hVm⟩, g1, g2, g3⟩⟩

@[deprecated entanglement_depends_on_bipartite_basis (since := "2026-12-12")]
alias state_alone_does_not_fix_entanglement_or_space := entanglement_depends_on_bipartite_basis

/-- The global von Neumann entropy difference between any two parameters is zero. -/
theorem unitary_evolution_no_intrinsic_arrow {ι : Type*} [Fintype ι] [DecidableEq ι]
    (sys : MadDogSystem ι) (ev : UnitaryEvolution ι) (t₁ t₂ : ℝ) :
    vonNeumannEntropy (evolvedState sys ev t₂) -
      vonNeumannEntropy (evolvedState sys ev t₁) = 0 := by
  have h1 := vonNeumann_unitaryConj (ev.isUnitary t₁) sys.ρ₀
  have h2 := vonNeumann_unitaryConj (ev.isUnitary t₂) sys.ρ₀
  change vonNeumannEntropy (unitaryConjDensity (ev.isUnitary t₂) sys.ρ₀) -
    vonNeumannEntropy (unitaryConjDensity (ev.isUnitary t₁) sys.ρ₀) = 0
  linarith

/-- For every natural number `d`, there is a system of dimension `2 ^ d`. -/
theorem madDogSystem_nonempty_two_pow (d : ℕ) :
    Nonempty (MadDogSystem (Fin (2 ^ d))) := by
  have hpos : 0 < 2 ^ d := Nat.two_pow_pos d
  let i0 : Fin (2 ^ d) := ⟨0, hpos⟩
  exact ⟨{
    H := 0
    isHermitian := Matrix.isHermitian_zero
    ρ₀ := basisState i0
  }⟩

@[deprecated madDogSystem_nonempty_two_pow (since := "2026-12-12")]
alias finite_hilbert_admits_all_dimensions := madDogSystem_nonempty_two_pow

/-- Instantiated ontology profile for Hilbert-space fundamentalism. -/
def profile : OntologyProfile where
  name := "Hilbert-Space Fundamentalism (Mad-Dog Everettianism)"
  citation := "Carroll & Singh (2019, What is Fundamental?); Cao, Carroll & Michalakis (2017); Cotler, Penington & Ranard (2019)"
  arena := .finiteHilbert
  upstreamOfSpacetime := true
  dynamics := .unitarySchrodinger
  spacetimeOrigin := .emergentFromEntanglementMetric
  derivesTimeArrowFromRecords := false
  recordMechanism := .unitaryDecoherenceNoLandauer
  derivesLandauerRecordCost := false
  pins := [.emergentMetricFromMI]

end

end Unification.Rivals.HilbertFundamentalism
