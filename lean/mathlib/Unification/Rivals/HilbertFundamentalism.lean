import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic
import Unification.Rivals.Interface

/-!
# Rival 1: Hilbert-Space Fundamentalism (Mad-Dog Everettianism & Space from Hilbert Space)

Formalises the core ontological commitments of Hilbert-space fundamentalism in its strongest
published form:

- **Sean M. Carroll and Ashmeet Singh (2019; arXiv:1801.08132, 2018 FQXi essay)**,
  *"Mad-Dog Everettianism: Quantum Mechanics at Its Most Minimal"*, in A. Aguirre,
  B. Foster, and Z. Merali (eds.), *What is Fundamental?*, pp. 95–104 (Springer).
- **ChunJun Cao, Sean M. Carroll, and Spyridon Michalakis (2017)**,
  *"Space from Hilbert Space: Recovering Geometry from Bulk Entanglement"*,
  *Physical Review D* 95, 024031.
- **Jordan S. Cotler, Geoffrey R. Penington, and Daniel H. Ranard (2019)**,
  *"Locality from the Spectrum"*, *Communications in Mathematical Physics* 368, 1267–1328.

## Core commitments (entered as structure fields, never global postulates)
1. **Arena (`MadDogSystem`):** An abstract finite-dimensional complex Hilbert space `ℂ^ι`
   with a state `ρ₀` and Hermitian Hamiltonian `H`, without any pre-given spatial manifold
   or tensor-product factorisation.
2. **Dynamics (`UnitaryEvolution`):** Globally reversible unitary evolution `ρ(t) = U(t) ρ₀ U(t)ᴴ`.
3. **Factorisation choice (`SpectralLocalityHypothesis`):** A chosen unitary change of basis
   `V` inducing a bipartite factorisation `ℂ^(a*b) ≃ ℂ^a ⊗ ℂ^b`.
4. **Abstract correlation-distance ansatz (`CCMMetricModel`):** Given an abstract symmetric
   positive function `MI : V → V → ℝ` bounded above by `I₀` with `MI x x = I₀`, defines
   `d(x, y) = -L * log (MI(x, y) / I₀)`. Note: `MI` is an abstract correlation field on `V`,
   not computed from a `MadDogSystem` density matrix's von Neumann mutual information.

## Summary of proved results
- **Derived properties of `CCMMetricModel`:** `ccmDistance_nonneg`, `ccmDistance_symm`,
  `ccmDistance_self_eq_zero`, `ccmDistance_antiMono`, `ccmDistance_tendsto_atTop`.
- **Bridge to Nine-Fourths:** `bridge_unitary_sector_matches_nine_fourths` (closed unitary
  evolution on `MadDogSystem` preserves purity and von Neumann entropy identically, while
  applying `pinchDensity blk` strictly increases von Neumann entropy iff off-block entries
  are nonzero).
- **Separating theorems:**
  - `state_alone_does_not_fix_entanglement_or_space` (via
    `EntanglementSharedStructure.entanglement_is_cut_relative`: for any pure unit vector
    `ψ : Fin (a * b) → ℂ` with `a, b ≥ 2`, there exist two `SpectralLocalityHypothesis a b`
    factorisations under one of which `ψ` is a product state (`S = 0`) and under the other
    maximally entangled (`S = log (min a b)`)).
  - `unitary_evolution_no_intrinsic_arrow` (for every `MadDogSystem` and `UnitaryEvolution`,
    global von Neumann entropy change `S(ρ(t₂)) - S(ρ(t₁)) = 0` for all `t₁, t₂`).
  - `finite_hilbert_admits_all_dimensions` (`MadDogSystem (Fin (2 ^ d))` is inhabited for
    every `d : ℕ`).
-/

namespace Unification.Rivals.HilbertFundamentalism

open Matrix Filter Topology
open Unification
open Unification.MeasurementAsErasure
open Unification.EntanglementSharedStructure
open Unification.TripodRecord

noncomputable section

/-- Minimal Mad-Dog Everettian system (Carroll & Singh 2019): a finite-dimensional Hilbert
space `ℂ^ι`, a Hermitian Hamiltonian `H`, and a normalized density state `ρ₀`, with no
pre-given spatial coordinates or tensor-product factorisation. -/
structure MadDogSystem (ι : Type*) [Fintype ι] [DecidableEq ι] where
  /-- Hermitian Hamiltonian generator on `ℂ^ι`. -/
  H : Matrix ι ι ℂ
  /-- Hermiticity of the Hamiltonian (`Hᴴ = H`). -/
  isHermitian : H.IsHermitian
  /-- Global quantum state on `ℂ^ι`. -/
  ρ₀ : DensityMatrix ι

/-- One-parameter family of global unitary operators representing closed Schrödinger evolution
`U(t) = exp(-i H t)`. -/
structure UnitaryEvolution (ι : Type*) [Fintype ι] [DecidableEq ι] where
  /-- Unitary propagator at parameter `t : ℝ`. -/
  U : ℝ → Matrix ι ι ℂ
  /-- Unitarity `U(t)ᴴ U(t) = I` for every `t`. -/
  isUnitary : ∀ t : ℝ, (U t)ᴴ * U t = 1
  /-- Identity at `t = 0`. -/
  zero_eq_one : U 0 = 1

/-- State of a `MadDogSystem` at parameter `t` under global unitary evolution. -/
def evolvedState {ι : Type*} [Fintype ι] [DecidableEq ι]
    (sys : MadDogSystem ι) (ev : UnitaryEvolution ι) (t : ℝ) : DensityMatrix ι :=
  unitaryConjDensity (ev.isUnitary t) sys.ρ₀

/-- Explicit hypothesis capturing Cotler–Penington–Ranard (2019) spectral locality:
the energy spectrum of `H` selects a distinguished bipartite (or multipartite) unitary
factorisation `V` of `ℂ^(a*b) ≃ ℂ^a ⊗ ℂ^b`. Kept as a hypothesis rather than a global
postulate. -/
structure SpectralLocalityHypothesis (a b : ℕ) where
  /-- Chosen unitary change of basis inducing the local tensor-product structure. -/
  V : Matrix (Fin (a * b)) (Fin (a * b)) ℂ
  /-- Unitarity of the selected factorisation map. -/
  isUnitary : IsUnitary V

/-- Abstract Cao–Carroll–Michalakis (2017) logarithmic correlation-distance ansatz on a set of
regions `V`: `d(x, y) = -L * log (MI(x, y) / I₀)`.
Note: `MI` is an abstract symmetric positive function bounded by `I₀`, not derived from the
von Neumann mutual information of a `MadDogSystem` state. -/
structure CCMMetricModel (V : Type*) where
  /-- Characteristic length scale `L > 0`. -/
  L : ℝ
  /-- Positivity of the length scale. -/
  hL : 0 < L
  /-- Reference maximal mutual information `I₀ > 0`. -/
  I₀ : ℝ
  /-- Positivity of the reference mutual information. -/
  hI₀ : 0 < I₀
  /-- Pairwise quantum mutual information `I(x : y)` between tensor factors. -/
  MI : V → V → ℝ
  /-- Symmetry of mutual information. -/
  mi_symm : ∀ x y, MI x y = MI y x
  /-- Positivity of mutual information between connected regions. -/
  mi_pos : ∀ x y, 0 < MI x y
  /-- Mutual information is bounded above by the reference ceiling `I₀`. -/
  mi_le_max : ∀ x y, MI x y ≤ I₀
  /-- Self-correlation attains the maximal ceiling `I₀`. -/
  mi_self : ∀ x, MI x x = I₀

/-- Entanglement distance `d(x, y) = -L * log (MI(x, y) / I₀)` (Cao–Carroll–Michalakis 2017). -/
def CCMMetricModel.dist {V : Type*} (m : CCMMetricModel V) (x y : V) : ℝ :=
  -m.L * Real.log (m.MI x y / m.I₀)

/-! ## Section 1: What Hilbert-Space Fundamentalism Derives (Steelman) -/

/-- **CCM metric nonnegativity:** whenever `0 < MI(x, y) ≤ I₀`, the entanglement distance
`d(x, y) = -L log(MI(x, y) / I₀)` is nonnegative. -/
theorem ccmDistance_nonneg {V : Type*} (m : CCMMetricModel V) (x y : V) :
    0 ≤ m.dist x y := by
  unfold CCMMetricModel.dist
  have hdiv_pos : 0 < m.MI x y / m.I₀ := div_pos (m.mi_pos x y) m.hI₀
  have hdiv_le : m.MI x y / m.I₀ ≤ 1 := (div_le_one m.hI₀).mpr (m.mi_le_max x y)
  have hlog_nonpos : Real.log (m.MI x y / m.I₀) ≤ 0 := Real.log_nonpos hdiv_pos.le hdiv_le
  nlinarith [m.hL]

/-- **CCM metric symmetry:** `d(x, y) = d(y, x)`. -/
theorem ccmDistance_symm {V : Type*} (m : CCMMetricModel V) (x y : V) :
    m.dist x y = m.dist y x := by
  unfold CCMMetricModel.dist
  rw [m.mi_symm x y]

/-- **CCM zero self-distance:** maximal self-correlation `MI(x, x) = I₀` yields `d(x, x) = 0`. -/
theorem ccmDistance_self_eq_zero {V : Type*} (m : CCMMetricModel V) (x : V) :
    m.dist x x = 0 := by
  unfold CCMMetricModel.dist
  rw [m.mi_self x, div_self m.hI₀.ne', Real.log_one, mul_zero]

/-- **CCM entanglement-distance anti-monotonicity:** strictly greater mutual information
between two regions strictly decreases their emergent spatial separation. -/
theorem ccmDistance_antiMono {V : Type*} (m : CCMMetricModel V) {x₁ y₁ x₂ y₂ : V}
    (hlt : m.MI x₁ y₁ < m.MI x₂ y₂) :
    m.dist x₂ y₂ < m.dist x₁ y₁ := by
  unfold CCMMetricModel.dist
  have hdiv1 : 0 < m.MI x₁ y₁ / m.I₀ := div_pos (m.mi_pos x₁ y₁) m.hI₀
  have hdiv_lt : m.MI x₁ y₁ / m.I₀ < m.MI x₂ y₂ / m.I₀ := div_lt_div_of_pos_right hlt m.hI₀
  have hlog_lt : Real.log (m.MI x₁ y₁ / m.I₀) < Real.log (m.MI x₂ y₂ / m.I₀) :=
    Real.log_lt_log hdiv1 hdiv_lt
  nlinarith [m.hL]

/-- **CCM disentangling limit:** as mutual information `I → 0⁺`, the emergent distance
`-L * log (I / I₀)` diverges to `+∞`. -/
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

/-- **Bridge (`bridge_unitary_sector_matches_nine_fourths`):**
Closed Mad-Dog unitary evolution preserves both purity and von Neumann entropy identically
for all `t`, matching the uncut reversible-whole sector of Nine-Fourths
(`MeasurementAsErasure.purity_unitaryConj`, `vonNeumann_unitaryConj`). Moreover,
introducing a block-diagonalisation cut `pinch blk` immediately produces strict von Neumann
entropy increase if and only if off-block coherences are nonzero. -/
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

/-- **Separating Theorem 1 (TPS non-uniqueness without a factorisation-selection criterion):**
Fix any pure unit vector `ψ : Fin (a * b) → ℂ` with `a, b ≥ 2`. There exist BOTH a
`SpectralLocalityHypothesis a b` factorisation `h_prod` under which `ψ` is a product state
(`S = 0`, `sharedDim = 1`) AND a `SpectralLocalityHypothesis a b` factorisation `h_max` under
which `ψ` is maximally entangled (`S = log (min a b)`, `sharedDim = min a b`). -/
theorem state_alone_does_not_fix_entanglement_or_space {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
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

/-- **Separating Theorem 2 (No intrinsic global entropy arrow from unitary dynamics alone):**
For every `MadDogSystem` and every `UnitaryEvolution`, the global von Neumann entropy
difference `S(ρ(t₂)) - S(ρ(t₁))` is identically `0` for all `t₁, t₂ : ℝ`. -/
theorem unitary_evolution_no_intrinsic_arrow {ι : Type*} [Fintype ι] [DecidableEq ι]
    (sys : MadDogSystem ι) (ev : UnitaryEvolution ι) (t₁ t₂ : ℝ) :
    vonNeumannEntropy (evolvedState sys ev t₂) -
      vonNeumannEntropy (evolvedState sys ev t₁) = 0 := by
  have h1 := vonNeumann_unitaryConj (ev.isUnitary t₁) sys.ρ₀
  have h2 := vonNeumann_unitaryConj (ev.isUnitary t₂) sys.ρ₀
  change vonNeumannEntropy (unitaryConjDensity (ev.isUnitary t₂) sys.ρ₀) -
    vonNeumannEntropy (unitaryConjDensity (ev.isUnitary t₁) sys.ρ₀) = 0
  linarith

/-- **Separating Theorem 3 (Hilbert-space postulates allow arbitrary qubit count `d`):**
For every natural number `d`, there exists a valid `MadDogSystem (Fin (2 ^ d))`. -/
theorem finite_hilbert_admits_all_dimensions (d : ℕ) :
    Nonempty (MadDogSystem (Fin (2 ^ d))) := by
  have hpos : 0 < 2 ^ d := Nat.two_pow_pos d
  let i0 : Fin (2 ^ d) := ⟨0, hpos⟩
  exact ⟨{
    H := 0
    isHermitian := Matrix.isHermitian_zero
    ρ₀ := basisState i0
  }⟩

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
