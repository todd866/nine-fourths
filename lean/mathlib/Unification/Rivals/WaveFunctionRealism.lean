import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Tactic
import Unification.Rivals.Interface

/-!
# Rival 2: Wave-Function Realism

Formalises the core ontological commitments of wave-function realism in its strongest
published form:

- **David Z. Albert (1996)**, *"Elementary Quantum Metaphysics"*, in J. T. Cushing,
  A. Fine, and S. Goldstein (eds.), *Bohmian Mechanics and Quantum Theory: An Appraisal*
  (Kluwer Academic Publishers, pp. 277–284).
- **Alyssa Ney (2021)**, *The World in the Wave Function: A Metaphysics for Quantum Physics*
  (Oxford University Press).

## Core commitments (entered as structure fields, never global postulates)
1. **Arena (`ConfigSpace N d`, `WaveFunctionField N d`):** Fundamental physical space is the
   high-dimensional `3N`-dimensional configuration space `ℝ^(3N)` (for `N` fundamental
   particles/degrees of freedom), on which the universal wave function `ψ : ℝ^(3N) → ℂ` is a
   local, separable physical field.
2. **Emergent 3D space (`HamiltonianGrouping`):** Following Albert (1996) and Ney (2021),
   manifest 3-dimensional space is recovered from the form of the Hamiltonian potential
   `V(r_i, r_j)` grouping the `3N` coordinates into `N` Euclidean triples.
3. **Dynamics:** Linear unitary Schrödinger evolution on configuration space (optionally
   augmented by a collapse law such as GRW or Bohmian guidance; here pure linear unitary
   evolution is represented via `DiscreteWaveEvolution`).

## Summary of proved results
- **Derived properties:** `wfr_local_amplitude_nonneg` (pointwise nonnegativity of `‖ψ(q)‖²`),
  `wfr_finrank_eq_mul`, `wfr_finrank_three_and_strict_gt`, and
  `hamiltonian_grouping_translation_invariant` (3D simultaneous translation invariance of
  `totalPotential` from a 3D translation-invariant pairwise potential).
- **Bridge to Nine-Fourths:** `bridge_3D_not_fundamental` (`Module.finrank ℝ (ConfigSpace N 3) > 3`
  for `N ≥ 2` alongside Nine-Fourths' `Whole.cuts_do_not_fix_whole` for `n ≥ 2`).
- **Separating theorems:**
  - `bare_config_space_regrouping_ambiguity` (`ConfigSpace 2 3 ≃ₗ[ℝ] ConfigSpace 3 2` and
    general `N₁ * d₁ = N₂ * d₂ → ConfigSpace N₁ d₁ ≃ₗ[ℝ] ConfigSpace N₂ d₂`: bare `ℝ^(3N)`
    does not pin `d = 3` without inputting a 3D Hamiltonian grouping).
  - `wfr_finite_dim_vs_infinite_whole` (WFR commits to a fixed finite metric dimension `3N`
    for fixed `N`, whereas Nine-Fourths' upstream whole is dimension-free with infinite
    separated border rank `InfiniteWhole.infMatMulLaw_borderRank_eq_top`).
  - `linear_unitary_wf_no_entropy_arrow` (pure linear unitary wave evolution preserves
    von Neumann entropy identically, so definite records and a thermodynamic arrow require
    an extra collapse mechanism or finite-memory cut).
-/

namespace Unification.Rivals.WaveFunctionRealism

open Matrix Finset
open Unification
open Unification.MeasurementAsErasure

noncomputable section

/-- `N`-particle configuration space in `d` manifest dimensions: `Fin N → Fin d → ℝ`. -/
abbrev ConfigSpace (N d : ℕ) := Fin N → Fin d → ℝ

/-- A fundamental wave function as a local complex field on `ConfigSpace N d`
(Albert 1996; Ney 2021). -/
structure WaveFunctionField (N d : ℕ) where
  /-- Field amplitude `ψ(q) ∈ ℂ` assigned locally to each configuration point `q`. -/
  psi : ConfigSpace N d → ℂ

/-- Local amplitude-squared density `|ψ(q)|²` at a single point `q` of configuration space. -/
def WaveFunctionField.localDensity {N d : ℕ} (wf : WaveFunctionField N d)
    (q : ConfigSpace N d) : ℝ :=
  ‖wf.psi q‖ ^ 2

/-- Albert (1996) / Ney (2021) dynamical Hamiltonian grouping: a pairwise potential on 3D
coordinate triples that depends only on coordinate differences `r_i - r_j`, selecting the
grouping of `3N` coordinates into `N` 3D positions. -/
structure HamiltonianGrouping (N : ℕ) where
  /-- Pairwise interaction potential between two 3D coordinate triples. -/
  pairPot : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ
  /-- Translation invariance of the pairwise potential in 3D manifest space. -/
  trans_inv : ∀ (r₁ r₂ a : Fin 3 → ℝ),
    pairPot (fun k => r₁ k + a k) (fun k => r₂ k + a k) = pairPot r₁ r₂

/-- Total interaction potential energy on `ConfigSpace N 3` determined by a
`HamiltonianGrouping`. -/
def HamiltonianGrouping.totalPotential {N : ℕ} (G : HamiltonianGrouping N)
    (q : ConfigSpace N 3) : ℝ :=
  ∑ i : Fin N, ∑ j : Fin N, G.pairPot (q i) (q j)

/-- Uniform 3D spatial translation acting on all `N` particle triples in `ConfigSpace N 3`. -/
def translate3D {N : ℕ} (a : Fin 3 → ℝ) (q : ConfigSpace N 3) : ConfigSpace N 3 :=
  fun i k => q i k + a k

/-- Finite-grid discretization of linear unitary Schrödinger dynamics on a configuration
lattice `Q`. -/
structure DiscreteWaveEvolution (Q : Type*) [Fintype Q] [DecidableEq Q] where
  /-- Initial wave-function density state on configuration lattice `Q`. -/
  ρ₀ : DensityMatrix Q
  /-- Linear unitary propagator `U(t)` on `ℂ^Q`. -/
  U : ℝ → Matrix Q Q ℂ
  /-- Unitarity of linear Schrödinger evolution. -/
  isUnitary : ∀ t : ℝ, (U t)ᴴ * U t = 1

/-! ## Section 1: What Wave-Function Realism Derives (Steelman) -/

/-- **Pointwise nonnegativity of `‖ψ(q)‖²`:** the squared-modulus density `localDensity q`
at every configuration point `q : ConfigSpace N 3` is nonnegative. -/
theorem wfr_local_amplitude_nonneg {N : ℕ} (wf : WaveFunctionField N 3)
    (q : ConfigSpace N 3) :
    0 ≤ wf.localDensity q := by
  unfold WaveFunctionField.localDensity
  positivity

/-- **Dimension of fundamental configuration space:** `ConfigSpace N d` is a finite-dimensional
real vector space of exact dimension `N * d` (so `3 * N` for `d = 3`). -/
theorem wfr_finrank_eq_mul (N d : ℕ) :
    Module.finrank ℝ (ConfigSpace N d) = N * d := by
  simp [ConfigSpace, Module.finrank_pi_fintype, Finset.sum_const, smul_eq_mul]

/-- For `d = 3`, `ConfigSpace N 3` has exact real dimension `3 * N`, strictly exceeding `3`
whenever `N ≥ 2`. -/
theorem wfr_finrank_three_and_strict_gt {N : ℕ} (hN : 2 ≤ N) :
    Module.finrank ℝ (ConfigSpace N 3) = 3 * N ∧ 3 < Module.finrank ℝ (ConfigSpace N 3) := by
  have h := wfr_finrank_eq_mul N 3
  constructor
  · linarith
  · omega

/-- **Emergent 3D symmetry from Hamiltonian grouping (Albert 1996; Ney 2021):**
a 3D-translation-invariant pairwise potential makes the total potential energy on `ℝ^(3N)`
invariant under simultaneous 3D shifts of all `N` particle triples. -/
theorem hamiltonian_grouping_translation_invariant {N : ℕ} (G : HamiltonianGrouping N)
    (a : Fin 3 → ℝ) (q : ConfigSpace N 3) :
    G.totalPotential (translate3D a q) = G.totalPotential q := by
  unfold HamiltonianGrouping.totalPotential translate3D
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  exact G.trans_inv (q i) (q j) a

/-! ## Section 2: Bridge to Nine-Fourths -/

/-- **Bridge (`bridge_3D_not_fundamental`):**
Both Wave-Function Realism and Nine-Fourths reject 3D space as the fundamental arena:
for `N ≥ 2`, WFR's arena has dimension `3N > 3`, while in Nine-Fourths (`n ≥ 2`) no
factorised cut of size `n²` determines the non-commutative whole. -/
theorem bridge_3D_not_fundamental {N n : ℕ} (hN : 2 ≤ N) (hn : 2 ≤ n) :
    3 < Module.finrank ℝ (ConfigSpace N 3) ∧
    (¬ ∃ (P : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] (Fin (n * n) → ℝ))
        (Q : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] (Fin (n * n) → ℝ))
        (R : (Fin (n * n) → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ),
        ∀ A B, A * B = R (Whole.diagLaw (Fin (n * n)) ℝ (P A) (Q B))) :=
  ⟨(wfr_finrank_three_and_strict_gt hN).2, Whole.cuts_do_not_fix_whole hn⟩

/-! ## Section 3: Separating Theorems -/

/-- **Separating Theorem 1 (Coordinate regrouping ambiguity of bare `ℝ^(3N)`):**
Whenever `N₁ * d₁ = N₂ * d₂`, the bare configuration spaces `ConfigSpace N₁ d₁` and
`ConfigSpace N₂ d₂` are linearly isomorphic over `ℝ`. In particular, 2 particles in 3D
(`ConfigSpace 2 3`), 3 particles in 2D (`ConfigSpace 3 2`), and 6 particles in 1D
(`ConfigSpace 6 1`) have isomorphic bare arenas. Hence the bare configuration space does
NOT pin `d = 3`; the 3D grouping must be supplied externally by the Hamiltonian potential. -/
theorem bare_config_space_regrouping_ambiguity {N₁ d₁ N₂ d₂ : ℕ}
    (h : N₁ * d₁ = N₂ * d₂) :
    Nonempty (ConfigSpace N₁ d₁ ≃ₗ[ℝ] ConfigSpace N₂ d₂) := by
  have h1 : Module.finrank ℝ (ConfigSpace N₁ d₁) = N₁ * d₁ := wfr_finrank_eq_mul N₁ d₁
  have h2 : Module.finrank ℝ (ConfigSpace N₂ d₂) = N₂ * d₂ := wfr_finrank_eq_mul N₂ d₂
  exact ⟨LinearEquiv.ofFinrankEq (ConfigSpace N₁ d₁) (ConfigSpace N₂ d₂) (by rw [h1, h2, h])⟩

/-- Concrete instance: 2 particles in 3D and 3 particles in 2D share an isomorphic bare
6-dimensional configuration space (`ℝ⁶`). -/
theorem two_particles_3D_equiv_three_particles_2D :
    Nonempty (ConfigSpace 2 3 ≃ₗ[ℝ] ConfigSpace 3 2) :=
  bare_config_space_regrouping_ambiguity (by norm_num)

/-- **Separating Theorem 2 (Fixed finite metric dimension vs. infinite-border-rank whole):**
For any fixed particle number `N`, `ConfigSpace N 3` has finite real dimension `3N`
(finite-dimensional metric space with an external time parameter), whereas Nine-Fourths'
upstream whole `InfiniteWhole.infMatMulLaw` has infinite separated border rank (`⊤`). -/
theorem wfr_finite_dim_vs_infinite_whole (N : ℕ) :
    Module.finrank ℝ (ConfigSpace N 3) = 3 * N ∧
    InfiniteWhole.borderRank InfiniteWhole.infMatMulLaw = ⊤ := by
  refine ⟨?_, InfiniteWhole.infMatMulLaw_borderRank_eq_top⟩
  have h := wfr_finrank_eq_mul N 3
  linarith

/-- **Separating Theorem 3 (Pure linear Schrödinger evolution yields no record arrow):**
Without appending a collapse law (e.g. GRW) or a finite recording cut with erasure,
linear unitary evolution on a configuration lattice `Q` keeps von Neumann entropy constant
for all `t : ℝ`. -/
theorem linear_unitary_wf_no_entropy_arrow {Q : Type*} [Fintype Q] [DecidableEq Q]
    (ev : DiscreteWaveEvolution Q) (t : ℝ) :
    vonNeumannEntropy (unitaryConjDensity (ev.isUnitary t) ev.ρ₀) =
      vonNeumannEntropy ev.ρ₀ :=
  vonNeumann_unitaryConj (ev.isUnitary t) ev.ρ₀

/-- Instantiated ontology profile for Wave-Function Realism. -/
def profile : OntologyProfile where
  name := "Wave-Function Realism"
  citation := "Albert (1996); Ney (2021)"
  arena := .highDimConfigSpace
  upstreamOfSpacetime := true
  dynamics := .linearWaveOrCollapse
  spacetimeOrigin := .emergentFromHamiltonianGrouping
  derivesTimeArrowFromRecords := false
  recordMechanism := .collapseOrBranchingAdded
  derivesLandauerRecordCost := false
  pins := []

end

end Unification.Rivals.WaveFunctionRealism
